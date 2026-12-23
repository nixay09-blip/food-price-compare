import asyncio
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from difflib import SequenceMatcher
import gzip
import html
import http.cookiejar
import json
import math
import os
import random
import re
import threading
import time
import urllib.parse
import urllib.request
from curl_cffi import requests as curl_requests

from matcher import brands_are_same, canonical_brand_key, strip_locality_tag, AMBIGUOUS_BRAND_WORDS

MAX_DELIVERY_KM = 10.0

STOPWORDS = {"and", "the", "for", "with", "of", "in", "on", "to", "a", "an", "by", "at"}
NON_VEG_WORDS = {
    "chicken", "mutton", "egg", "fish", "prawn", "shrimp", "crab", "meat",
    "keema", "pepperoni", "salami", "anchovy", "sausage", "bacon", "ham",
    "lamb", "pork", "nonveg",
}
NON_VEG_RE = re.compile(r"\bnon[\s-]*veg\b", flags=re.I)

# Only words implied by single-category chains (e.g., "Margherita Pizza" -> "Margherita" at Pizza Hut, "Whopper Burger" -> "Whopper" at BK)
OPTIONAL_DISH_SUFFIXES = {"pizza", "pizzas", "burger", "burgers"}
RAW_INGREDIENT_WORDS = {
    "veg", "nonveg", "chicken", "mutton", "egg", "fish", "prawn", "paneer",
    "cheese", "masala", "butter", "spicy", "classic", "double", "triple",
    "crispy", "grilled", "fried", "tandoori", "special", "plain", "fresh",
    "sweet", "hot", "cold", "mini", "large", "medium", "regular",
}

GENERIC_BRAND_SUFFIXES = {
    "pizza", "pizzas", "burger", "burgers", "biryani", "coffee", "cafe",
    "bakery", "restaurant", "restaurants", "bar", "kitchen", "express",
    "delivery", "india", "official", "foods", "food", "outlet", "store",
    "the", "by",
}

MULTIPACK_RE = re.compile(
    r"(?:^\s*\d+\s+[a-z]"
    r"|\b\d+\s*(?:x|pcs?|pieces?|pack|packs|set|nos?)\b"
    r"|\b\d+\s*in\s*\d+\b"
    r"|\b(?:pack|set|buy|get|for|box\s+of)\s+\d+"
    r"|\+|&"
    r"|\b(?:combo|meal|feast|bucket|platter|hamper|party|duo|trio|doubles|family\s+pack|value\s+pack)\b)",
    flags=re.I,
)

# Only pure generic tokens that should NEVER become standalone locality slugs
HARD_SKIP_AREA_TOKENS = {
    "road", "marg", "lane", "street", "sector", "phase", "block", "area",
    "opp", "near", "main", "new", "old", "upper", "lower", "central", "city",
    "town", "locality", "station", "railway", "chowk", "circle", "cross",
    "east", "west", "north", "south", "india",
    "maharashtra", "gujarat", "karnataka", "delhi", "tamil", "nadu",
    "telangana", "bengal", "pradesh", "rajasthan", "kerala", "punjab",
    "haryana", "bihar", "odisha", "assam", "goa", "jharkhand", "uttarakhand",
    "chhattisgarh", "himachal", "andhra", "madhya", "uttar",
}

# Landmarks/building names that are NOT Zomato delivery localities
INSTITUTION_WORDS = {
    "college", "university", "school", "institute", "hospital", "clinic",
    "chawl", "society", "residency", "apartments", "apartment", "enclave",
    "heights", "hights", "tower", "towers", "building", "complex", "villa",
    "villas", "bungalow", "mandir", "temple", "masjid", "church", "gurudwara",
    "mall", "plaza", "campus", "hostel", "pg",
}

DIRECTION_WORDS = {"east", "west", "north", "south"}
JOINABLE_SUFFIXES = {"gate", "baug", "bagh", "wadi", "puri", "nagar", "ganj", "chowk", "bazar", "bazaar"}

BAD_ZOMATO_CITY_SLUGS = {
    "webroutes", "php", "mobile", "partner", "blog", "who-we-are",
    "contact", "policies", "city", "about", "careers", "press",
    "investor-relations", "collections", "collection", "ncr-restaurants",
    "india", "gift-card", "live", "blinkit", "hyperpure", "gold",
}
BAD_ZOMATO_REST_SLUGS = {
    "delivery", "restaurants", "dine-out", "nightlife", "collection",
    "collections", "order-food-online", "order", "menu", "reviews",
    "photos", "info", "book", "table-booking", "offers", "gold",
    "top-rated", "trending", "newly-opened", "pure-veg", "great-offers",
}
BAD_ZOMATO_REST_PREFIXES = (
    "best-", "top-", "restaurants-in-", "food-in-", "delivery-in-",
    "dish-", "places-to-eat-", "order-", "cafes-in-", "pubs-in-",
)

SKIP_MENU_KEYS = {
    "addons", "addongroups", "addonchoices", "variants", "variantsv2",
    "variantgroups", "customizations", "modifiergroups", "offers",
    "promotions", "coupons", "reviews", "ratings", "rating",
    "recommendedfilters", "facets", "filters",
}

BANK_OFFER_RE = re.compile(
    r"\b(?:hdfc|icici|axis|sbi|kotak|rupay|cred|paytm|phonepe|simpl|lazypay|"
    r"amex|american\s+express|citi|hsbc|rbl|indusind|au\s+bank|onecard|"
    r"mobikwik|freecharge|amazon\s+pay|airtel|bhim|upi|visa|mastercard|"
    r"credit\s+card|debit\s+card|netbanking|wallet|cashback\s+with|federal\s+bank|"
    r"yes\s+bank|idfc|bob|bank\s+of\s+baroda|canara|slice|jupiter|fi\s+money)\b",
    flags=re.I,
)

SWIGGY_PLATFORM_FEE = 12.0
ZOMATO_PLATFORM_FEE = 14.99
DEFAULT_PACKAGING_FEE = 10.0


def _estimate_delivery_fee(dist_km: float, app: str = "Swiggy") -> float:
    d = dist_km if (isinstance(dist_km, (int, float)) and 0 < dist_km < 50) else 2.5
    if app == "Swiggy":
        if d <= 2.0:
            return 39.0
        if d <= 4.0:
            return 49.0
        if d <= 6.0:
            return 59.0
        return 69.0
    if d <= 2.0:
        return 35.0
    if d <= 4.0:
        return 45.0
    if d <= 6.0:
        return 55.0
    return 65.0


def _clean_coupon_code(raw_code: str) -> str:
    s = re.sub(r"^(?:use\s+code|use|code|coupon)\s*[:\-]?\s*", "", str(raw_code or "").strip(), flags=re.I)
    m = re.match(r"^([A-Z0-9]{3,18})\b", s.upper())
    if not m:
        return ""
    code = m.group(1)
    if code in {"FLAT", "DEAL", "OFF", "SAVE", "UPTO", "ABOVE", "FREE", "ITEMS", "EXTRA", "GET", "USE", "CODE", "NEW"}:
        return ""
    return code


def _parse_offer_entry(header: str = "", subheader: str = "", code: str = "", desc: str = "", source: str = "live"):
    combined = " ".join(clean_name(p) for p in [header, subheader, code, desc] if p).strip()
    if not combined or BANK_OFFER_RE.search(combined):
        return None
    if re.search(r"\bitems?\s+at\s*₹?\s*\d+\b", combined, flags=re.I) and not re.search(r"\boff\b|%", combined, flags=re.I):
        return None

    clean_code = _clean_coupon_code(code)
    if not clean_code:
        mc = re.search(r"\b(?:use\s+code|use|code)\s*[:\-]?\s*([A-Z0-9]{4,18})\b", combined, flags=re.I)
        if mc:
            clean_code = _clean_coupon_code(mc.group(1))

    min_order = 0.0
    m_min = re.search(r"\b(?:above|over|min(?:imum)?\s*(?:order|cart|spend)?|orders?\s+(?:of|above|over))\s*(?:₹|rs\.?)?\s*(\d+(?:\.\d+)?)", combined, flags=re.I)
    if m_min:
        min_order = float(m_min.group(1))

    max_disc = 0.0
    m_max = re.search(r"\b(?:up\s*to|upto|max(?:imum)?)\s*(?:₹|rs\.?)?\s*(\d+(?:\.\d+)?)", combined, flags=re.I)
    if m_max:
        max_disc = float(m_max.group(1))

    m_pct = re.search(r"(\d+(?:\.\d+)?)\s*%\s*off\b", combined, flags=re.I)
    if m_pct:
        pct = float(m_pct.group(1))
        if not (1 <= pct <= 90):
            return None
        cap = max_disc if max_disc > 0 else 100.0
        lbl = f"{int(pct) if pct.is_integer() else pct}% OFF"
        if max_disc > 0:
            lbl += f" up to ₹{int(max_disc) if max_disc.is_integer() else max_disc}"
        if min_order > 0:
            lbl += f" above ₹{int(min_order) if min_order.is_integer() else min_order}"
        return {
            "code": clean_code,
            "label": lbl,
            "type": "percent",
            "value": pct,
            "max_discount": cap,
            "min_order": min_order,
            "source": source,
        }

    m_flat = re.search(r"(?:flat\s+)?(?:₹|rs\.?)\s*(\d+(?:\.\d+)?)\s*off\b|\bsave\s+(?:₹|rs\.?)\s*(\d+(?:\.\d+)?)", combined, flags=re.I)
    if m_flat:
        amt = float(m_flat.group(1) or m_flat.group(2))
        if not (10 <= amt <= 1000):
            return None
        lbl = f"₹{int(amt) if amt.is_integer() else amt} OFF"
        if min_order > 0:
            lbl += f" above ₹{int(min_order) if min_order.is_integer() else min_order}"
        return {
            "code": clean_code,
            "label": lbl,
            "type": "flat",
            "value": amt,
            "max_discount": amt,
            "min_order": min_order,
            "source": source,
        }
    return None


def _dedupe_offers(offers: list) -> list:
    out, seen = [], set()
    for o in offers or []:
        if not isinstance(o, dict):
            continue
        k = (o.get("code", ""), o.get("type", ""), o.get("value", 0), o.get("max_discount", 0), o.get("min_order", 0))
        if k not in seen:
            seen.add(k)
            out.append(o)
    out.sort(key=lambda x: (0 if x.get("code") else 1, -float(x.get("max_discount") or 0), float(x.get("min_order") or 0)))
    return out[:4]


def _extract_swiggy_fees(rest_info: dict, dist_km: float) -> tuple:
    """Returns (delivery_fee, delivery_fee_source, packaging_fee)."""
    del_fee = None
    del_source = "est"
    if isinstance(rest_info, dict):
        fd = rest_info.get("feeDetails") if isinstance(rest_info.get("feeDetails"), dict) else {}
        raw_total = fd.get("totalFee")
        if raw_total is None and isinstance(fd.get("fees"), list):
            parts = []
            for f_obj in fd["fees"]:
                if isinstance(f_obj, dict) and f_obj.get("fee") is not None:
                    v = _safe_float(f_obj.get("fee"))
                    if v is not None and v >= 0:
                        parts.append(v)
            if parts:
                raw_total = sum(parts)
        raw_num = _safe_float(raw_total)
        if raw_num is not None and raw_num >= 0:
            if raw_num == 0:
                del_fee = 0.0
                del_source = "live"
            elif raw_num >= 300:
                cand = round(raw_num / 100.0, 2)
                if 0 <= cand <= 200:
                    del_fee = cand
                    del_source = "live"
            elif raw_num <= 200:
                del_fee = round(raw_num, 2)
                del_source = "live"

        if del_fee is None and isinstance(fd.get("message"), str):
            msg_clean = re.sub(r"<[^>]+>", " ", html.unescape(fd["message"]))
            if "free delivery" in msg_clean.lower():
                del_fee = 0.0
                del_source = "live"
            else:
                m_f = re.search(r"(?:₹|rs\.?)\s*(\d+(?:\.\d+)?)", msg_clean, flags=re.I)
                if m_f:
                    val = float(m_f.group(1))
                    if 0 <= val <= 200:
                        del_fee = val
                        del_source = "live"

    if del_fee is None:
        del_fee = _estimate_delivery_fee(dist_km, "Swiggy")
        del_source = "est"

    pack_fee = DEFAULT_PACKAGING_FEE
    if isinstance(rest_info, dict):
        raw_pack = _safe_float(rest_info.get("packagingCharges") or rest_info.get("packingCharges"))
        if raw_pack is not None and 0 <= raw_pack <= 10000:
            pack_fee = round(raw_pack / 100.0, 2) if raw_pack >= 300 else round(raw_pack, 2)

    return del_fee, del_source, pack_fee


def _extract_swiggy_offers(rest_info: dict, menu_data: dict = None) -> list:
    found = []
    if isinstance(rest_info, dict):
        v3 = rest_info.get("aggregatedDiscountInfoV3")
        if isinstance(v3, dict):
            parsed = _parse_offer_entry(
                v3.get("header") or "",
                v3.get("subHeader") or "",
                v3.get("couponCode") or "",
                v3.get("discountTag") or "",
                source="live",
            )
            if parsed:
                found.append(parsed)

        for key_v in ("aggregatedDiscountInfoV2", "aggregatedDiscountInfo"):
            v2 = rest_info.get(key_v)
            if isinstance(v2, dict):
                for dl in (v2.get("descriptionList") or []) + (v2.get("shortDescriptionList") or []):
                    if isinstance(dl, dict) and dl.get("meta"):
                        parsed = _parse_offer_entry(dl.get("meta") or "", "", "", "", source="live")
                        if parsed:
                            found.append(parsed)

    if isinstance(menu_data, dict):
        def walk_sw_offers(node):
            if isinstance(node, dict):
                if "couponCode" in node or (node.get("offerIds") and node.get("header")):
                    parsed = _parse_offer_entry(
                        node.get("header") or "",
                        node.get("description") or "",
                        node.get("couponCode") or "",
                        node.get("offerTag") or "",
                        source="live",
                    )
                    if parsed:
                        found.append(parsed)
                for v in node.values():
                    if isinstance(v, (dict, list)):
                        walk_sw_offers(v)
            elif isinstance(node, list):
                for it in node:
                    walk_sw_offers(it)
        walk_sw_offers(menu_data)

    return _dedupe_offers(found)


def _extract_zomato_offers_and_fees(data: dict, dist_km: float) -> tuple:
    """Returns (offers_list, delivery_fee, delivery_fee_source, packaging_fee)."""
    found = []
    del_fee = None
    del_source = "est"

    if isinstance(data, dict):
        page_data = data.get("page_data") if isinstance(data.get("page_data"), dict) else data

        def walk_z_offers(node, depth=0):
            if depth > 8:
                return
            if isinstance(node, dict):
                title = node.get("title") or node.get("header") or node.get("offerText") or ""
                subtitle = node.get("subtitle") or node.get("subTitle") or node.get("description") or node.get("subtext") or ""
                code = node.get("voucher_code") or node.get("promoCode") or node.get("couponCode") or node.get("code") or ""
                if isinstance(title, str) and (
                    code or "off" in title.lower() or "%" in title
                    or (isinstance(subtitle, str) and ("use code" in subtitle.lower() or "above" in subtitle.lower()))
                ):
                    if not node.get("price") and not node.get("default_price") and len(title) <= 120:
                        parsed = _parse_offer_entry(title, subtitle if isinstance(subtitle, str) else "", code if isinstance(code, str) else "", "", source="live")
                        if parsed:
                            found.append(parsed)
                nonlocal del_fee, del_source
                if del_fee is None:
                    raw_df = node.get("delivery_fee") or node.get("deliveryFee")
                    if isinstance(raw_df, (int, float)) and 0 <= raw_df <= 200:
                        del_fee = round(float(raw_df), 2)
                        del_source = "live"
                    elif isinstance(raw_df, str):
                        if "free" in raw_df.lower():
                            del_fee = 0.0
                            del_source = "live"
                        else:
                            mf = re.search(r"(\d+(?:\.\d+)?)", raw_df)
                            if mf and 0 <= float(mf.group(1)) <= 200:
                                del_fee = float(mf.group(1))
                                del_source = "live"

                for k, v in node.items():
                    if k.lower() in ("menus", "categories", "items", "reviews", "photos"):
                        continue
                    if isinstance(v, (dict, list)):
                        walk_z_offers(v, depth + 1)
            elif isinstance(node, list):
                for it in node[:40]:
                    walk_z_offers(it, depth + 1)

        walk_z_offers(page_data)

    if del_fee is None:
        del_fee = _estimate_delivery_fee(dist_km, "Zomato")
        del_source = "est"

    return _dedupe_offers(found), del_fee, del_source, DEFAULT_PACKAGING_FEE


BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

_CACHED_ZOMATO_PROXY = {"url": "", "ts": 0.0}
_ZOMATO_LOC_CACHE = {}
_ZOMATO_LOC_CACHE_LOCK = threading.Lock()


def _haversine_km(lat1, lng1, lat2, lng2) -> float:
    r = 6371.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def clean_name(text: str) -> str:
    t = html.unescape(str(text or ""))
    t = re.sub(r"\s+", " ", t).strip()
    return t.rstrip(".,- ")


def _safe_float(val):
    if val is None or val == "":
        return None
    try:
        return float(val)
    except Exception:
        return None


def _parse_distance_km(val) -> float:
    if isinstance(val, (int, float)) and val >= 0:
        return float(val)
    if isinstance(val, str):
        m = re.search(r"(\d+(?:\.\d+)?)\s*(km|m)\b", val.lower())
        if m:
            num = float(m.group(1))
            return round(num / 1000.0 if m.group(2) == "m" else num, 2)
    return 99.0


def _sanitize_city_slug(raw_slug: str, brand: str = "") -> str:
    s = re.sub(r"[^a-z0-9-]+", "-", clean_name(raw_slug).lower()).strip("-")
    if not s:
        return ""
    s = re.sub(r"-(delivery|store|outlet|restaurants)$", "", s).strip("-")
    if brand:
        b_tok = re.sub(r"[^a-z0-9]+", "-", brand.lower().strip()).strip("-").split("-")[0]
        if len(b_tok) >= 4 and s.endswith("-" + b_tok):
            s = s[: -(len(b_tok) + 1)].strip("-")
    return s


def _dedupe_slugs(slug_list: list) -> list:
    out = []
    for s in slug_list:
        clean = re.sub(r"[^a-z0-9-]+", "-", (s or "").lower().strip()).strip("-")
        if clean and clean not in out:
            out.append(clean)
    return out


def _dedupe_texts(items: list) -> list:
    out, seen = [], set()
    for x in items:
        c = clean_name(x)
        kl = c.lower()
        if c and kl not in seen:
            seen.add(kl)
            out.append(c)
    return out


def format_rest_with_locality(rest_name: str, locality: str) -> str:
    r = clean_name(rest_name)
    loc = clean_name(locality)
    if not loc or "(" in r or loc.lower() in r.lower():
        return r
    return f"{r} ({loc})"


def format_brand_display(brand: str) -> str:
    words = clean_name(brand).split()
    out = []
    for w in words:
        if any(c.isupper() for c in w):
            out.append(w)
        else:
            out.append(w[0].upper() + w[1:] if w else "")
    return " ".join(out)


def clean_highlight_phrase(dish_name: str) -> str:
    t = clean_name(dish_name)
    t = re.sub(r"\[.*?\]|\(.*?\)", "", t)
    t = re.sub(r"\s+", " ", t).strip().rstrip(".,- ")
    return t


def append_text_highlight(url: str, dish_name: str) -> str:
    phrase = clean_highlight_phrase(dish_name)
    words = phrase.split()
    if len(words) > 4:
        phrase = " ".join(words[:4])
    if not phrase or not url:
        return url
    base = url.split("#")[0]
    encoded = urllib.parse.quote(phrase, safe="").replace("-", "%2D")
    return f"{base}#:~:text={encoded}"


def get_short_brand_query(brand: str, dish: str) -> str:
    b_words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", "", brand).split() if w]
    d_words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", "", dish).split() if w]
    combined, seen = [], set()
    for w in b_words + d_words:
        wl = w.lower()
        if wl not in seen:
            seen.add(wl)
            combined.append(w)
    return " ".join(combined)


# ---------------- STRICT BRAND MATCHING (ALL-INDIA SAFE) ----------------
def _brand_norm_tokens(text: str) -> list:
    t = strip_locality_tag(clean_name(text))
    t = re.sub(r"\(.*?\)|\[.*?\]", " ", t)
    t = re.split(r"\s+-\s+|\s+\|\s+", t)[0]
    t = t.replace("&", " and ")
    t = re.sub(r"['’`´]", "", t.lower())
    t = re.sub(r"[^a-z0-9\s]", " ", t)
    return [w for w in t.split() if w]


def _is_exact_brand_match(rest_name: str, brand: str) -> bool:
    if not (brand or "").strip():
        return True
    r_toks = _brand_norm_tokens(rest_name)
    b_toks = _brand_norm_tokens(brand)
    if not r_toks or not b_toks:
        return False

    # Strip leading "the" only if matching base matches
    r_core = r_toks[1:] if len(r_toks) > 1 and r_toks[0] == "the" else r_toks
    b_core = b_toks[1:] if len(b_toks) > 1 and b_toks[0] == "the" else b_toks

    if r_core == b_core:
        return True

    # Reject "The Pizza Project by Oven Story" for "Oven Story Pizza"
    if "by" in r_core and "by" not in b_core:
        return False

    # Reject prefixed clones like "Mario Pizza Hut", "New Domino's Pizza", "Royal KFC"
    if len(r_core) > len(b_core) and r_core[-len(b_core):] == b_core:
        return False
    # Check when restaurant contains brand tokens starting after extra prefix word(s)
    b_len = len(b_core)
    if len(r_core) >= b_len:
        if r_core[:b_len] == b_core:
            extras = r_core[b_len:]
            # Allow only generic outlet/category suffixes (e.g., "Pizza Hut Express", "Domino's Pizza")
            if all(e in GENERIC_BRAND_SUFFIXES for e in extras):
                return True
            return False

    # Handle e.g. user types "Oven Story Pizza", outlet is "Oven Story"
    if len(b_core) > len(r_core) and b_core[:len(r_core)] == r_core:
        b_extras = b_core[len(r_core):]
        if all(e in GENERIC_BRAND_SUFFIXES for e in b_extras) and r_core[0] not in AMBIGUOUS_BRAND_WORDS:
            return True

    # Handle minor spelling difference ONLY if token count matches and first token aligns
    if len(r_core) == len(b_core):
        r_str = "".join(r_core)
        b_str = "".join(b_core)
        if SequenceMatcher(None, r_str, b_str).ratio() >= 0.88:
            return True

    # Fall back to matcher.brands_are_same ONLY if no extra non-generic prefix exists
    if brands_are_same(rest_name, brand):
        b_set = set(b_core)
        extra_tokens = [t for t in r_core if t not in b_set]
        if all(t in GENERIC_BRAND_SUFFIXES for t in extra_tokens):
            return True
    return False


# ---------------- DYNAMIC DISH MATCHING ----------------
def _stem(word: str) -> str:
    w = (word or "").lower().strip()
    if len(w) > 3 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) > 3 and w.endswith("es") and w not in ("cheese", "fries", "noodles"):
        return w[:-2]
    if len(w) > 3 and w.endswith("s") and w not in ("fries", "noodles"):
        return w[:-1]
    return w


def _meaningful_tokens(text: str) -> list:
    raw = re.sub(r"[^a-z0-9\s]", " ", clean_name(text).lower()).split()
    return [w for w in raw if len(w) >= 2 and w not in STOPWORDS]


def _word_matches_list(q_word: str, dish_tokens: list) -> float:
    qs = _stem(q_word)
    best = 0.0
    for dt in dish_tokens:
        ds = _stem(dt)
        if q_word == dt or qs == ds:
            return 1.0
        if len(qs) >= 4 and len(ds) >= 4 and (qs in ds or ds in qs):
            best = max(best, 0.90)
        elif len(qs) >= 4 and len(ds) >= 4 and abs(len(qs) - len(ds)) <= 2:
            ratio = SequenceMatcher(None, qs, ds).ratio()
            if ratio >= 0.75:
                best = max(best, ratio)
    return best


def _is_multipack_or_combo(dish_name: str, user_query: str) -> bool:
    if MULTIPACK_RE.search(user_query or ""):
        return False
    # Ignore "(Serves 1)" when checking multipacks
    cleaned = re.sub(r"\(\s*serves?\s*1\s*\)|\[\s*serves?\s*1\s*\]", "", dish_name or "", flags=re.I)
    return bool(MULTIPACK_RE.search(cleaned))


def _violates_veg_preference(dish_name: str, user_query: str) -> bool:
    q_toks = _meaningful_tokens(user_query)
    q_has_nv = bool(NON_VEG_RE.search(user_query or "")) or bool(set(q_toks) & NON_VEG_WORDS)
    if not q_has_nv:
        # Handle minor typos in non-veg queries (e.g. "chiken biryani", "muton")
        nv_long = [w for w in NON_VEG_WORDS if len(w) >= 4]
        for qt in q_toks:
            if qt.startswith("veg") or qt.startswith("eggless"):
                continue
            if _word_matches_list(qt, nv_long) >= 0.80:
                q_has_nv = True
                break
    if q_has_nv:
        return False
    d_has_nv = bool(NON_VEG_RE.search(dish_name or "")) or bool(set(_meaningful_tokens(dish_name)) & NON_VEG_WORDS)
    return d_has_nv


def compute_query_coverage(dish_name: str, user_query: str) -> tuple:
    q_tokens = list(dict.fromkeys(_meaningful_tokens(user_query)))
    d_tokens = _meaningful_tokens(dish_name)
    if not q_tokens or not d_tokens:
        return (0.0, 0, len(q_tokens))

    score_sum = 0.0
    matched = 0
    for qw in q_tokens:
        m = _word_matches_list(qw, d_tokens)
        if m >= 0.75:
            matched += 1
            score_sum += m
    return (score_sum / len(q_tokens), matched, len(q_tokens))


def filter_matching_dishes(dishes: list, user_query: str, name_key: str = "name") -> list:
    q_tokens = list(dict.fromkeys(_meaningful_tokens(user_query)))
    if not q_tokens:
        return dishes

    # Allow dropping implied suffix ("pizza"/"burger") ONLY when remaining core has a real dish name (not just "chicken"/"paneer"/"cheese")
    core_q = [w for w in q_tokens if w not in OPTIONAL_DISH_SUFFIXES]
    allow_core_drop = bool(
        core_q
        and len(core_q) < len(q_tokens)
        and any(w not in RAW_INGREDIENT_WORDS for w in core_q)
    )

    tier_exact_single = []
    tier_exact_any = []
    tier_partial_single = []

    for d in dishes:
        dname = d.get(name_key) or ""
        if not dname or _violates_veg_preference(dname, user_query):
            continue
        cov, matched, total = compute_query_coverage(dname, user_query)
        is_combo = _is_multipack_or_combo(dname, user_query)

        if matched == total and cov >= 0.75:
            if not is_combo:
                tier_exact_single.append(d)
            else:
                tier_exact_any.append(d)
        elif total >= 2 and not is_combo:
            if matched >= max(1, total - 1) and cov >= 0.55:
                tier_partial_single.append(d)
            elif allow_core_drop:
                d_toks = _meaningful_tokens(dname)
                if len(d_toks) <= len(core_q) + 1:
                    core_cov, core_matched, core_total = compute_query_coverage(dname, " ".join(core_q))
                    if core_matched == core_total and core_cov >= 0.80:
                        tier_partial_single.append(d)

    if tier_exact_single:
        return tier_exact_single
    if tier_exact_any:
        return tier_exact_any
    return tier_partial_single


def _norm_dish_text(text: str) -> str:
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9\s]", " ", clean_name(text).lower())).strip()


def _swiggy_twin_rank(z_dish: str, target_dishes: list) -> tuple:
    if not target_dishes:
        return (2, 0.0, 99)
    zn = _norm_dish_text(z_dish)
    best_sim, best_idx = 0.0, 99
    for idx, td in enumerate(target_dishes):
        tn = _norm_dish_text(td)
        if not tn:
            continue
        if zn == tn:
            return (0, -1.0, idx)
        sim = SequenceMatcher(None, zn, tn).ratio()
        if sim > best_sim:
            best_sim, best_idx = sim, idx
    if best_sim >= 0.78:
        return (1, -round(best_sim, 2), best_idx)
    return (2, -round(best_sim, 2), 99)


def dish_rank_key(dish_name: str, user_query: str, price: float, dist_km: float = 0.0, is_open: bool = True) -> tuple:
    cov, matched, total = compute_query_coverage(dish_name, user_query)
    missing = max(0, total - matched)
    is_combo = 1 if _is_multipack_or_combo(dish_name, user_query) else 0

    d_clean = _norm_dish_text(dish_name)
    q_clean = re.sub(r"[^a-z0-9\s]", " ", clean_name(user_query).lower()).strip()
    sim = SequenceMatcher(None, d_clean, q_clean).ratio()
    extra_words = abs(len(_meaningful_tokens(d_clean)) - len(_meaningful_tokens(q_clean)))

    return (
        0 if is_open else 1,
        is_combo,
        missing,
        -round(cov, 2),
        -round(sim, 2),
        round(dist_km, 1),
        extra_words,
        price,
    )


def build_zomato_order_url(raw_url: str, dish_name: str) -> str:
    clean_u = (raw_url or "").split("?")[0].split("#")[0].rstrip("/")
    clean_u = re.sub(r"/(info|book|menu|reviews|photos|order)$", "", clean_u)
    if clean_u:
        clean_u = f"{clean_u}/order"
    return append_text_highlight(clean_u, dish_name)


def _extract_zomato_rest_slug(store_url: str) -> str:
    parts = [p for p in urllib.parse.urlparse(store_url).path.strip("/").split("/") if p]
    if len(parts) >= 2:
        return parts[1].lower()
    return parts[0].lower() if parts else ""


def _extract_locality_from_swiggy_slug(rest_slug: str, rest_name: str = "") -> str:
    if not rest_slug:
        return ""
    s = re.sub(r"-rest\d+$", "", rest_slug.lower().strip()).strip("-")
    b_toks = _brand_norm_tokens(rest_name) if rest_name else []
    s_toks = [t for t in s.split("-") if t]
    if b_toks and len(s_toks) > len(b_toks) and s_toks[:len(b_toks)] == b_toks:
        rem = s_toks[len(b_toks):]
    elif b_toks and len(b_toks) > 1 and len(s_toks) > 1 and s_toks[0] == b_toks[0]:
        rem = s_toks[1:]
        while rem and rem[0] in b_toks[1:]:
            rem = rem[1:]
    else:
        return ""
    rem = [t for t in rem if not t.isdigit()]
    if 1 <= len(rem) <= 3:
        candidate = " ".join(rem)
        if not any(w in INSTITUTION_WORDS for w in rem):
            return candidate.title()
    return ""


def _resolve_initial_zomato_city_slug(location: str, live_cities: list = None) -> str:
    if live_cities:
        first_c = _sanitize_city_slug(live_cities[0])
        if first_c:
            return first_c
    return _sanitize_city_slug(location)


def _make_opener(extra_cookies: dict = None):
    cj = http.cookiejar.CookieJar()
    if extra_cookies:
        for domain, pairs in extra_cookies.items():
            for k, v in pairs.items():
                cookie = http.cookiejar.Cookie(
                    version=0, name=k, value=v, port=None, port_specified=False,
                    domain=domain, domain_specified=True, domain_initial_dot=True,
                    path="/", path_specified=True, secure=True, expires=None,
                    discard=True, comment=None, comment_url=None, rest={}
                )
                cj.set_cookie(cookie)
    return urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))


def _read_resp_text(resp) -> str:
    raw_bytes = resp.read()
    if resp.headers.get("Content-Encoding", "").lower() == "gzip" or raw_bytes[:2] == b"\x1f\x8b":
        try:
            raw_bytes = gzip.decompress(raw_bytes)
        except Exception:
            pass
    return raw_bytes.decode("utf-8", errors="ignore")


def _expand_area_text_to_slugs(text: str) -> list:
    cleaned = re.sub(r"\b\d{6}\b", "", clean_name(text).lower())
    cleaned = re.sub(r"[^a-z0-9\s-]", " ", cleaned)
    words = [w for w in cleaned.split() if w]
    if not words:
        return []

    # Skip pure landmarks/institutions (e.g. "Vidyavardhini College Of Engineering")
    if any(w in INSTITUTION_WORDS for w in words):
        return []

    out = []

    def push(s: str):
        s = re.sub(r"-+", "-", (s or "").strip("-"))
        if s and len(s) >= 3 and s not in HARD_SKIP_AREA_TOKENS and s not in out:
            out.append(s)

    # 1. Full slug (e.g. "vasai-west", "connaught-place", "mira-road", "koramangala-5th-block")
    push("-".join(words))

    # 2. Without directional words ("vasai-west" -> "vasai", "mira-road-east" -> "mira-road", "thane-west" -> "thane")
    no_dir = [w for w in words if w not in DIRECTION_WORDS]
    if no_dir and no_dir != words:
        push("-".join(no_dir))

    # 3. Handle Indian "X Road" areas ("vasai-road" -> "vasai", "vasai-road-west" -> "vasai-west" & "vasai")
    if "road" in words:
        no_road = [w for w in words if w != "road"]
        if no_road:
            push("-".join(no_road))
        no_road_dir = [w for w in no_road if w not in DIRECTION_WORDS]
        if no_road_dir:
            push("-".join(no_road_dir))

    # 4. Handle block/sector suffixes ("koramangala-5th-block" -> "koramangala", "salt-lake-sector-v" -> "salt-lake")
    base_before_marker = []
    for w in words:
        if w in ("sector", "phase", "block", "stage", "layout", "extension", "ext") or re.match(r"^\d+(st|nd|rd|th)?$", w):
            break
        base_before_marker.append(w)
    if base_before_marker and len(base_before_marker) < len(words):
        push("-".join(base_before_marker))
        if len(base_before_marker) >= 1 and base_before_marker[-1] in ("road",):
            push("-".join(base_before_marker[:-1]))

    # 5. Joinable Indian suffixes ("chandni-chowk" -> "chandnichowk", "malabar-hill", "om-nagar" -> "omnagar")
    if len(words) == 2 and words[1] in JOINABLE_SUFFIXES:
        push("".join(words))

    return _dedupe_slugs(out)


def _area_search_queries(target_areas: list, live_areas: list, area: str, location: str) -> list:
    queries = []

    def push_q(q: str):
        c = re.sub(r"\s+", " ", clean_name(q))
        if not c or len(c) < 3:
            return
        low = c.lower()
        if any(w in low.split() for w in INSTITUTION_WORDS):
            return
        if c not in queries and low not in [x.lower() for x in queries]:
            queries.append(c)

    # First priority: user-provided delivery area (e.g. "Connaught Place" stays subzone:505!)
    # (Institutions like "Vidyavardhini College" are skipped, and city-only hits like "Om Nagar" won't break the loop!)
    for seg in (area or "").split(","):
        push_q(seg)

    # Second priority: real Swiggy target brand areaNames + their base names (saves Om Nagar -> Vasai!)
    for ta in (target_areas or []):
        push_q(ta)
        words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", " ", ta).split() if w]
        base = " ".join(w for w in words if w.lower() not in DIRECTION_WORDS and w.lower() != "road")
        if base and base.lower() != ta.lower():
            push_q(base)

    # Third priority: top Swiggy nearby restaurant areaNames & city fallback
    for la in (live_areas or [])[:4]:
        push_q(la)
        words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", " ", la).split() if w]
        base = " ".join(w for w in words if w.lower() not in DIRECTION_WORDS and w.lower() != "road")
        if base and base.lower() != la.lower():
            push_q(base)
    if location:
        push_q(location)

    return queries[:8]


# ---------------- 1. SWIGGY LIVE ENGINE ----------------
def is_swiggy_unserviceable(data: dict) -> bool:
    if not isinstance(data, dict):
        return True
    raw_dump = json.dumps(data).lower()
    return any(k in raw_dump for k in ("location_unserviceable", "swiggy_not_present", "not present at this location"))


def build_swiggy_direct_url(rest_info: dict, dish_name: str, raw_city_slug: str) -> str:
    rest_id = str(rest_info.get("id", "")).strip()
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    rest_slug = str(slugs.get("restaurant") or rest_info.get("slugString") or "").strip().strip("/")
    rest_slug = re.sub(r"^https?://[^/]+/", "", rest_slug)
    rest_slug = re.sub(r"^city/[^/]+/", "", rest_slug)
    city_s = str(slugs.get("city") or raw_city_slug or "").strip().strip("/")

    clean_dish = clean_highlight_phrase(dish_name) or dish_name
    q = urllib.parse.quote_plus(clean_dish)
    if rest_id and rest_slug and city_s:
        if f"rest{rest_id}" not in rest_slug:
            rest_slug = f"{rest_slug}-rest{rest_id}"
        base_url = f"https://www.swiggy.com/city/{city_s}/{rest_slug}?query={q}"
        return append_text_highlight(base_url, dish_name)

    rest_name = clean_name(rest_info.get("name", ""))
    fallback_q = urllib.parse.quote_plus(f"{rest_name} {clean_dish}".strip())
    fallback = f"https://www.swiggy.com/search?query={fallback_q}"
    return append_text_highlight(fallback, dish_name)


def _swiggy_rest_distance(rest_info: dict, user_lat=None, user_lng=None) -> float:
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    travel_km = sla.get("lastMileTravel")
    dist_km = float(travel_km) if isinstance(travel_km, (int, float)) and travel_km > 0 else 99.0

    lat_long = rest_info.get("latLong") or ""
    if user_lat is not None and user_lng is not None and "," in str(lat_long):
        try:
            rlat, rlng = [float(x.strip()) for x in str(lat_long).split(",")[:2]]
            geo_km = round(_haversine_km(user_lat, user_lng, rlat, rlng), 2)
            if dist_km == 99.0:
                dist_km = geo_km
        except Exception:
            pass
    return dist_km


def _swiggy_is_open(rest_info: dict) -> bool:
    if not isinstance(rest_info, dict):
        return True
    avail = rest_info.get("availability")
    if isinstance(avail, dict) and avail.get("opened") is False:
        return False
    if rest_info.get("isOpen") is False:
        return False
    return True


def _is_swiggy_rest_in_range(rest_info: dict, dist_km: float) -> bool:
    if not rest_info:
        return True
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    serviceability = str(sla.get("serviceability") or "").upper()
    # Trust Swiggy's own SERVICEABLE flag even for 8-12 km suburbs/Tier-2 outlets
    if serviceability == "SERVICEABLE":
        return dist_km <= 14.0 or dist_km == 99.0
    if dist_km > MAX_DELIVERY_KM and dist_km != 99.0:
        return False
    if not _swiggy_is_open(rest_info):
        return True
    if rest_info.get("unserviceable") is True:
        return False
    if serviceability and serviceability not in ("SERVICEABLE", "CLOSED"):
        return False
    return True


def _record_swiggy_city(rest_info: dict, city_counter: Counter, brand: str = ""):
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    c_slug = _sanitize_city_slug(slugs.get("city") or "", brand)
    if c_slug and len(c_slug) >= 3:
        city_counter[c_slug] += 1


def _resolve_display_locality(rest_info: dict, user_location: str = "", user_area: str = "") -> str:
    # Always preserve Swiggy's true outlet areaName/locality (NEVER overwrite with user_location!)
    area_name = clean_name(rest_info.get("areaName") or "")
    loc_name = clean_name(rest_info.get("locality") or "")
    if area_name:
        return area_name
    if loc_name:
        return loc_name
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    from_slug = _extract_locality_from_swiggy_slug(slugs.get("restaurant") or "", rest_info.get("name") or "")
    if from_slug:
        return from_slug
    return clean_name(user_location)


def _record_swiggy_area_hints(rest_info: dict, area_counter: Counter):
    area_name = clean_name(rest_info.get("areaName") or "")
    if area_name and len(area_name) >= 3:
        area_counter[area_name] += 2
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    slug_loc = _extract_locality_from_swiggy_slug(slugs.get("restaurant") or "", rest_info.get("name") or "")
    if slug_loc and len(slug_loc) >= 3 and slug_loc.lower() != area_name.lower():
        area_counter[slug_loc] += 1


def extract_swiggy_candidates(
    obj,
    candidates,
    area_counter: Counter,
    city_counter: Counter,
    raw_city_slug: str,
    user_lat=None,
    user_lng=None,
    user_location: str = "",
    user_area: str = "",
    brand: str = "",
    current_rest=None,
):
    if isinstance(obj, dict):
        rest_obj = obj.get("restaurant")
        if isinstance(rest_obj, dict):
            rest_block = rest_obj.get("info")
            if isinstance(rest_block, dict) and rest_block.get("name"):
                current_rest = rest_block

        info = obj.get("info")
        if isinstance(info, dict) and info.get("name"):
            if not (info.get("price") or info.get("defaultPrice") or info.get("finalPrice")) and (info.get("cuisines") or info.get("avgRating")):
                current_rest = info
            elif info.get("price") or info.get("defaultPrice") or info.get("finalPrice"):
                if info.get("inStock") == 0:
                    return
                raw_price = info.get("price") or info.get("defaultPrice") or info.get("finalPrice") or 0
                price = round(raw_price / 100, 2)
                if price > 0:
                    rest_info = current_rest or {}
                    dist_km = _swiggy_rest_distance(rest_info, user_lat, user_lng)
                    if not _is_swiggy_rest_in_range(rest_info, dist_km):
                        return

                    is_open = _swiggy_is_open(rest_info)
                    _record_swiggy_city(rest_info, city_counter, brand)
                    _record_swiggy_area_hints(rest_info, area_counter)
                    locality = _resolve_display_locality(rest_info, user_location, user_area)

                    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
                    slug_loc = _extract_locality_from_swiggy_slug(slugs.get("restaurant") or "", rest_info.get("name") or "")

                    dish_clean = clean_name(info.get("name"))
                    rest_name = clean_name(rest_info.get("name", "Swiggy Restaurant"))
                    display_rest = format_rest_with_locality(rest_name, locality)

                    del_fee, del_src, pack_fee = _extract_swiggy_fees(rest_info, dist_km)
                    sw_offers = _extract_swiggy_offers(rest_info)
                    candidates.append({
                        "dish_name": dish_clean,
                        "restaurant": display_rest,
                        "raw_restaurant": rest_name,
                        "locality": locality,
                        "slug_locality": slug_loc,
                        "base_price": price,
                        "delivery_fee": del_fee,
                        "delivery_fee_source": del_src,
                        "packaging_fee": pack_fee,
                        "platform_fee": SWIGGY_PLATFORM_FEE,
                        "offers": sw_offers,
                        "distance_km": dist_km,
                        "is_open": is_open,
                        "url": build_swiggy_direct_url(rest_info, dish_clean, raw_city_slug),
                    })
                    return

        for k, v in obj.items():
            if k.lower() in SKIP_MENU_KEYS:
                continue
            extract_swiggy_candidates(
                v, candidates, area_counter, city_counter, raw_city_slug,
                user_lat, user_lng, user_location, user_area, brand, current_rest
            )
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_candidates(
                item, candidates, area_counter, city_counter, raw_city_slug,
                user_lat, user_lng, user_location, user_area, brand, current_rest
            )


def extract_swiggy_restaurants(obj, out_list: list, seen_ids: set, area_counter: Counter, city_counter: Counter, user_lat=None, user_lng=None, brand: str = ""):
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("id") and info.get("name") and (info.get("cuisines") or info.get("avgRating")):
            rid = str(info["id"]).strip()
            if rid and rid not in seen_ids:
                dist_km = _swiggy_rest_distance(info, user_lat, user_lng)
                if _is_swiggy_rest_in_range(info, dist_km):
                    seen_ids.add(rid)
                    _record_swiggy_city(info, city_counter, brand)
                    _record_swiggy_area_hints(info, area_counter)
                    out_list.append({
                        "id": rid,
                        "info": info,
                        "distance_km": dist_km,
                        "is_open": _swiggy_is_open(info),
                    })
        for k, v in obj.items():
            if k.lower() in SKIP_MENU_KEYS:
                continue
            extract_swiggy_restaurants(v, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_restaurants(item, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)


def extract_swiggy_menu_dishes(obj, dishes: list, seen: set):
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("name") and (info.get("price") or info.get("defaultPrice") or info.get("finalPrice")):
            if info.get("inStock") == 0:
                return
            raw_price = info.get("price") or info.get("defaultPrice") or info.get("finalPrice") or 0
            price = round(raw_price / 100, 2)
            name = clean_name(info.get("name"))
            if 15 <= price <= 5000 and len(name) >= 3 and name.lower() not in seen:
                seen.add(name.lower())
                dishes.append({"name": name, "price": price})
                return
        for k, v in obj.items():
            if k.lower() in SKIP_MENU_KEYS:
                continue
            extract_swiggy_menu_dishes(v, dishes, seen)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_menu_dishes(item, dishes, seen)


def pick_swiggy_items(candidates: list, dish: str, brand: str = "", limit: int = 8):
    valid_pool = filter_matching_dishes(candidates, dish, name_key="dish_name")
    if not valid_pool:
        return []

    selected = []
    seen_brands = set()

    if brand.strip():
        brand_pool = [
            c for c in valid_pool
            if _is_exact_brand_match(c.get("raw_restaurant", c["restaurant"]), brand)
        ]
        if brand_pool:
            brand_pool.sort(
                key=lambda x: dish_rank_key(
                    x["dish_name"], dish, x["base_price"], x.get("distance_km", 99.0), x.get("is_open", True)
                )
            )
            seen_dish_names = set()
            for cand in brand_pool:
                dn = cand["dish_name"].lower()
                if dn in seen_dish_names:
                    continue
                seen_dish_names.add(dn)
                selected.append(cand)
                if len(seen_dish_names) >= 5:
                    break
            seen_brands.add(canonical_brand_key(brand_pool[0].get("raw_restaurant", brand_pool[0]["restaurant"])))

    other_pool = list(valid_pool)
    other_pool.sort(
        key=lambda x: dish_rank_key(
            x["dish_name"], dish, x["base_price"], x.get("distance_km", 99.0), x.get("is_open", True)
        )
    )

    others_added = 0
    for c in other_pool:
        r_key = canonical_brand_key(c.get("raw_restaurant", c["restaurant"]))
        if r_key in seen_brands:
            continue
        seen_brands.add(r_key)
        selected.append(c)
        others_added += 1
        if others_added >= limit:
            break

    return [
        {
            "app": "Swiggy",
            "query_dish": dish,
            "restaurant": item["restaurant"],
            "locality": item.get("locality", ""),
            "slug_locality": item.get("slug_locality", ""),
            "dish_name": item["dish_name"],
            "base_price": item["base_price"],
            "delivery_fee": item.get("delivery_fee", _estimate_delivery_fee(item.get("distance_km", 2.5), "Swiggy")),
            "delivery_fee_source": item.get("delivery_fee_source", "est"),
            "packaging_fee": item.get("packaging_fee", DEFAULT_PACKAGING_FEE),
            "platform_fee": item.get("platform_fee", SWIGGY_PLATFORM_FEE),
            "discount": 0,
            "offers": item.get("offers") or [],
            "distance_km": item.get("distance_km", 99.0),
            "is_open": item.get("is_open", True),
            "url": item["url"],
        }
        for item in selected
    ]


def _fetch_swiggy_sync(dish: str, location: str, brand: str, lat: float, lng: float, area: str):
    results = []
    seen_keys = set()
    area_counter = Counter()
    city_counter = Counter()
    raw_city_slug = _sanitize_city_slug(location, brand)

    loc_cookie = urllib.parse.quote(json.dumps({
        "lat": lat, "lng": lng,
        "address": area or location,
        "area": area or "",
        "showUserDefaultAddressHint": False,
    }))
    opener = _make_opener({
        ".swiggy.com": {
            "userLocation": loc_cookie,
            "_guest_tid": str(random.randint(10000000, 99999999)),
        }
    })

    def call_json(api_url: str, referer: str = "https://www.swiggy.com/search"):
        req = urllib.request.Request(
            api_url,
            headers={
                "User-Agent": BROWSER_UA,
                "Accept": "application/json, text/plain, */*",
                "Accept-Encoding": "gzip",
                "Referer": referer,
                "x-requested-with": "XMLHttpRequest",
            },
        )
        try:
            with opener.open(req, timeout=7) as resp:
                raw = _read_resp_text(resp)
                if raw.strip().startswith("{"):
                    return json.loads(raw)
        except Exception as e:
            print(f"Swiggy HTTP warning ({api_url[:65]}):", e)
        return None

    def call_search(query: str, tab: str = "DISH"):
        encoded = urllib.parse.quote(query)
        url = (
            f"https://www.swiggy.com/dapi/restaurants/search/v3"
            f"?lat={lat}&lng={lng}&str={encoded}&trackingId=null"
            f"&submitAction=ENTER&queryUniqueId={random.randint(100000, 999999)}&selectedPLTab={tab}"
        )
        return call_json(url)

    def add_items(items):
        for it in items:
            key = (it["app"], canonical_brand_key(it["restaurant"]), it["dish_name"].lower())
            if key not in seen_keys:
                seen_keys.add(key)
                results.append(it)

    has_target_brand = False

    if brand:
        data_b = call_search(get_short_brand_query(brand, dish), tab="DISH")
        if data_b and not is_swiggy_unserviceable(data_b):
            cand_b = []
            extract_swiggy_candidates(data_b, cand_b, area_counter, city_counter, raw_city_slug, lat, lng, location, area, brand)
            picked_b = pick_swiggy_items(cand_b, dish, brand=brand, limit=4)
            add_items(picked_b)
            has_target_brand = any(_is_exact_brand_match(it["restaurant"], brand) for it in results)

        if not has_target_brand:
            data_r = call_search(brand, tab="RESTAURANT")
            if data_r and not is_swiggy_unserviceable(data_r):
                rests = []
                extract_swiggy_restaurants(data_r, rests, set(), area_counter, city_counter, lat, lng, brand)
                matching_rests = [r for r in rests if _is_exact_brand_match(r["info"].get("name", ""), brand)]
                matching_rests.sort(key=lambda r: (0 if r["is_open"] else 1, r["distance_km"]))

                for r_obj in matching_rests[:2]:
                    rid = r_obj["id"]
                    menu_url = (
                        f"https://www.swiggy.com/dapi/menu/pl?page-type=REGULAR_MENU&complete-menu=true"
                        f"&lat={lat}&lng={lng}&restaurantId={rid}"
                    )
                    menu_data = call_json(menu_url, referer="https://www.swiggy.com/")
                    if not menu_data:
                        continue
                    dishes_found = []
                    extract_swiggy_menu_dishes(menu_data, dishes_found, set())
                    matches = filter_matching_dishes(dishes_found, dish, name_key="name")
                    if matches:
                        matches.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
                        r_info = r_obj["info"]
                        locality = _resolve_display_locality(r_info, location, area)
                        slugs = r_info.get("slugs") if isinstance(r_info.get("slugs"), dict) else {}
                        slug_loc = _extract_locality_from_swiggy_slug(slugs.get("restaurant") or "", r_info.get("name") or "")
                        r_name = clean_name(r_info.get("name", format_brand_display(brand)))
                        disp_rest = format_rest_with_locality(r_name, locality)
                        del_fee, del_src, pack_fee = _extract_swiggy_fees(r_info, r_obj["distance_km"])
                        sw_offers = _extract_swiggy_offers(r_info, menu_data)
                        batch = []
                        for best in matches[:5]:
                            batch.append({
                                "app": "Swiggy",
                                "query_dish": dish,
                                "restaurant": disp_rest,
                                "locality": locality,
                                "slug_locality": slug_loc,
                                "dish_name": best["name"],
                                "base_price": best["price"],
                                "delivery_fee": del_fee,
                                "delivery_fee_source": del_src,
                                "packaging_fee": pack_fee,
                                "platform_fee": SWIGGY_PLATFORM_FEE,
                                "discount": 0,
                                "offers": sw_offers,
                                "distance_km": r_obj["distance_km"],
                                "is_open": r_obj["is_open"],
                                "url": build_swiggy_direct_url(r_info, best["name"], raw_city_slug),
                            })
                        add_items(batch)
                        break

    data_g = call_search(dish, tab="DISH")
    if data_g and not is_swiggy_unserviceable(data_g):
        cand_g = []
        extract_swiggy_candidates(data_g, cand_g, area_counter, city_counter, raw_city_slug, lat, lng, location, area, brand)
        add_items(pick_swiggy_items(cand_g, dish, brand=brand, limit=8))

    top_areas = [name for name, _ in area_counter.most_common(8)]
    top_cities = _dedupe_slugs([c for c, _ in city_counter.most_common(3)])
    return results, top_areas, top_cities


# ---------------- 2. ZOMATO DYNAMIC ENGINE ----------------
def _get_working_zomato_proxy() -> str:
    env_proxy = os.getenv("ZOMATO_PROXY_URL", "").strip()
    if env_proxy:
        return env_proxy

    now = time.time()
    if _CACHED_ZOMATO_PROXY["url"] and (now - _CACHED_ZOMATO_PROXY["ts"] < 900):
        return _CACHED_ZOMATO_PROXY["url"]

    candidates = []
    proxy_sources = [
        "https://api.proxyscrape.com/v4/free-proxy-list/get?request=display_proxies&protocol=http&timeout=2500&country=IN,SG,AE,GB&ssl=yes&anonymity=elite,anonymous&proxy_format=ipport&format=text",
        "https://cdn.jsdelivr.net/gh/proxyscrape/free-proxy-list@main/proxies/protocols/https/data.txt",
    ]
    for src in proxy_sources:
        try:
            req = urllib.request.Request(src, headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=3) as resp:
                lines = resp.read().decode("utf-8", errors="ignore").splitlines()
                for ln in lines:
                    p = re.sub(r"^https?://", "", ln.strip(), flags=re.I)
                    if re.match(r"^\d+\.\d+\.\d+\.\d+:\d+$", p):
                        full_p = f"http://{p}"
                        if full_p not in candidates:
                            candidates.append(full_p)
            if len(candidates) >= 16:
                break
        except Exception as e:
            print(f"Proxy list fetch warning: {e}")

    if not candidates:
        return ""

    def test_proxy(p_url: str) -> str:
        try:
            r = curl_requests.get(
                "https://www.zomato.com/webroutes/location/search?q=india",
                impersonate="chrome",
                headers={"Accept": "application/json, text/plain, */*", "Referer": "https://www.zomato.com/"},
                proxies={"http": p_url, "https": p_url},
                timeout=2.5,
            )
            if r.status_code == 200 and "locationSuggestions" in (r.text or ""):
                return p_url
        except Exception:
            pass
        return ""

    with ThreadPoolExecutor(max_workers=16) as pool:
        for res in pool.map(test_proxy, candidates[:16]):
            if res:
                _CACHED_ZOMATO_PROXY["url"] = res
                _CACHED_ZOMATO_PROXY["ts"] = time.time()
                return res
    return ""


def _extract_zomato_page_meta(warm_body: str, warm_url: str, fallback_slug: str) -> dict:
    meta = {"city_slug": fallback_slug, "city_id": None, "csrf": ""}
    if not warm_body:
        return meta

    m_csrf = re.search(r'\\?"csrfToken\\?"\s*:\s*\\?"([^"\\]+)', warm_body)
    if not m_csrf:
        m_csrf = re.search(r'\\?"csrf\\?"\s*:\s*\\?"([^"\\]{12,})', warm_body)
    if m_csrf:
        meta["csrf"] = m_csrf.group(1)

    m_cid = re.search(r'\\?"(?:cityId|city_id)\\?"\s*:\s*(\d{1,4})\b', warm_body)
    if m_cid:
        cid_val = int(m_cid.group(1))
        if cid_val > 0:
            meta["city_id"] = cid_val

    path_parts = [p for p in urllib.parse.urlparse(warm_url or "").path.strip("/").split("/") if p]
    if path_parts and path_parts[0].lower() not in BAD_ZOMATO_CITY_SLUGS:
        meta["city_slug"] = path_parts[0].lower()

    m_canon = re.search(
        r'<link[^>]+rel=["\']canonical["\'][^>]+href=["\']https?://(?:www\.)?zomato\.com/([a-z0-9-]+)/',
        warm_body, flags=re.I,
    )
    if m_canon and m_canon.group(1).lower() not in BAD_ZOMATO_CITY_SLUGS:
        meta["city_slug"] = m_canon.group(1).lower()

    slug_hits = Counter()
    for m_u in re.finditer(r'(?:https?://www\.zomato\.com)?/([a-z0-9-]+)/[a-z0-9-]+/order\b', warm_body, flags=re.I):
        cand = m_u.group(1).lower()
        if cand not in BAD_ZOMATO_CITY_SLUGS and not cand.endswith("-restaurants"):
            slug_hits[cand] += 1
    if slug_hits:
        top_slug, top_count = slug_hits.most_common(1)[0]
        if top_count >= 2:
            meta["city_slug"] = top_slug

    return meta


def _extract_city_slug_from_loc_obj(loc_obj: dict) -> str:
    if not isinstance(loc_obj, dict):
        return ""
    for key in ("url", "entity_url", "order_url"):
        val = loc_obj.get(key)
        if isinstance(val, str) and "/" in val:
            parts = [p for p in urllib.parse.urlparse(val).path.strip("/").split("/") if p]
            if parts and parts[0].lower() not in BAD_ZOMATO_CITY_SLUGS:
                return _sanitize_city_slug(parts[0])
    c_name = loc_obj.get("city_name") or ""
    if c_name:
        cn_low = clean_name(c_name).lower()
        if cn_low in ("delhi", "new delhi", "delhi ncr", "ncr", "gurgaon", "gurugram", "noida", "ghaziabad", "faridabad", "greater noida"):
            return "ncr"
        if cn_low in ("bengaluru", "bangalore"):
            return "bangalore"
        if cn_low in ("navi mumbai", "thane", "vasai", "vasai virar", "vasai-virar", "mira bhayandar", "mira-bhayandar", "kalyan", "dombivli", "ulhasnagar", "bhiwandi"):
            return "mumbai"
        if cn_low in ("calcutta", "kolkata", "howrah", "salt lake"):
            return "kolkata"
        if cn_low in ("madras", "chennai"):
            return "chennai"
        if cn_low in ("secunderabad", "hyderabad"):
            return "hyderabad"
        if cn_low in ("pimpri chinchwad", "pimpri-chinchwad", "pune"):
            return "pune"
        if cn_low in ("gandhinagar",):
            return "ahmedabad"
        if cn_low in ("mohali", "panchkula", "chandigarh"):
            return "chandigarh"
        if cn_low in ("cochin", "kochi", "ernakulam"):
            return "kochi"
        return _sanitize_city_slug(cn_low)
    return ""


def _pick_best_zomato_location(sugs: list, area_hint: str, user_lat=None, user_lng=None) -> dict:
    if not sugs:
        return {}
    hint_low = clean_name(area_hint).lower()
    scored = []

    for s in sugs:
        if not isinstance(s, dict):
            continue
        title = clean_name(s.get("entity_title") or s.get("display_title") or s.get("entity_name") or "")
        e_type = (s.get("entity_type") or s.get("location_type") or "").lower()
        subzone_id = int(s.get("delivery_subzone_id") or 0)
        is_subzone = 0 if (e_type in ("delivery_subzone", "subzone") or subzone_id > 0) else (1 if e_type == "zone" else 2)

        lat_f = _safe_float(s.get("entity_latitude")) or 0.0
        lng_f = _safe_float(s.get("entity_longitude")) or 0.0
        dist = 999.0
        if user_lat is not None and user_lng is not None and lat_f and lng_f:
            dist = _haversine_km(user_lat, user_lng, lat_f, lng_f)
            if dist > 35.0:
                continue

        title_low = title.lower()
        if hint_low and title_low == hint_low:
            hint_score = 0
        elif hint_low and (hint_low in title_low or title_low in hint_low):
            hint_score = 1
        else:
            hint_score = 2
        scored.append(((is_subzone, hint_score, round(dist, 1)), s))

    if not scored:
        return {}
    scored.sort(key=lambda x: x[0])
    return scored[0][1]


def _build_dynamic_locality_slugs(
    target_areas: list,
    live_areas: list,
    live_cities: list,
    area: str,
    location: str = "",
    city_slug: str = "",
) -> list:
    raw_slugs = []

    def push_many(text: str):
        for s in _expand_area_text_to_slugs(text):
            if s not in raw_slugs:
                raw_slugs.append(s)

    def push_raw(s: str):
        s = re.sub(r"-+", "-", (s or "").lower().strip("-"))
        if s and len(s) >= 3 and s not in HARD_SKIP_AREA_TOKENS and s not in raw_slugs:
            raw_slugs.append(s)

    # 1. User-provided area segments (keeps "connaught-place" at the top)
    for seg in (area or "").split(","):
        push_many(seg)

    # 2. Actual Swiggy brand outlet areas (split on commas so "Gandhi Market, Minto Road" -> "minto-road" too!)
    for ta in (target_areas or []):
        for part in str(ta).split(","):
            push_many(part)

    # 3. Top Swiggy nearby restaurant areas (e.g. "Bhabola Naka", "Vasai West")
    for la in (live_areas or []):
        for part in str(la).split(","):
            push_many(part)

    # 4. City / location fallback
    loc_s = _sanitize_city_slug(location) if location else ""
    if location:
        push_many(location)
        if loc_s:
            push_raw(loc_s)

    for lc in (live_cities or []):
        push_raw(lc)

    # Include location slug FIRST for NCR/metro sub-cities (e.g. "new-delhi", "gurgaon", "noida", "thane")
    city_suffixes = []
    for cs_cand in [loc_s, city_slug] + [_sanitize_city_slug(lc) for lc in (live_cities or [])]:
        if cs_cand and cs_cand not in city_suffixes:
            city_suffixes.append(cs_cand)

    # Interleave base + primary city suffix for top areas (e.g. connaught-place, connaught-place-new-delhi, minto-road, minto-road-new-delhi)
    final_slugs = []
    primary_suffix = city_suffixes[0] if city_suffixes else ""
    for idx_s, s in enumerate(raw_slugs):
        if s not in final_slugs:
            final_slugs.append(s)
        if idx_s < 5 and primary_suffix and s != primary_suffix and not s.endswith(f"-{primary_suffix}"):
            suff = f"{s}-{primary_suffix}"
            if suff not in final_slugs:
                final_slugs.append(suff)
    for s in raw_slugs[:8]:
        if s.endswith("-locality"):
            continue
        for cs in city_suffixes[1:3]:
            if s != cs and not s.endswith(f"-{cs}"):
                suff = f"{s}-{cs}"
                if suff not in final_slugs:
                    final_slugs.append(suff)

    return final_slugs[:20]


def _brand_slug_variants(brand: str) -> list:
    clean_b = strip_locality_tag(clean_name(brand))
    clean_b = re.sub(r"\(.*?\)|\[.*?\]", " ", clean_b)
    clean_b = re.split(r"\s+-\s+", clean_b)[0]
    raw = re.sub(r"['’`´]", "", clean_b.lower())
    raw = re.sub(r"[^a-z0-9\s]", " ", raw).strip()
    s1 = re.sub(r"\s+", "-", raw)

    variants = [s1] if s1 else []
    no_suffix = re.sub(
        r"-(pizza|pizzas|burgers|burger|biryani|coffee|bakery|restaurant|restaurants|cafe|bar|kitchen|express)$",
        "", s1,
    )
    if no_suffix and no_suffix != s1 and len(no_suffix) >= 4 and no_suffix.replace("-", " ") not in AMBIGUOUS_BRAND_WORDS:
        variants.append(no_suffix)

    return variants[:2]


def _parse_zomato_price(val) -> float:
    if isinstance(val, (int, float)) and val > 0:
        return float(val)
    if isinstance(val, str):
        m = re.search(r"(\d+(?:\.\d+)?)", val.replace(",", ""))
        if m:
            return float(m.group(1))
    return 0.0


def _extract_zomato_rest_meta(data: dict) -> dict:
    meta = {"name": "", "locality": "", "lat": None, "lng": None, "is_open": True}
    try:
        sections = data.get("page_data", {}).get("sections", {})
        basic = sections.get("SECTION_BASIC_INFO", {})
        contact = sections.get("SECTION_RES_CONTACT", {})

        if isinstance(basic, dict):
            meta["name"] = clean_name(basic.get("name") or "")
            loc_obj = basic.get("locality") or {}
            if isinstance(loc_obj, dict):
                meta["locality"] = clean_name(loc_obj.get("name") or "")
            elif isinstance(loc_obj, str):
                meta["locality"] = clean_name(loc_obj)

            timing = basic.get("timing") if isinstance(basic.get("timing"), dict) else {}
            status_txt = str(basic.get("res_status_text") or timing.get("timing_desc") or "").lower()
            if timing.get("is_open") is False or basic.get("is_delivering_now") is False:
                meta["is_open"] = False
            elif any(w in status_txt for w in ("closed", "opens at", "opens tomorrow", "not accepting", "temporarily")):
                meta["is_open"] = False

        if isinstance(contact, dict):
            if not meta["locality"]:
                meta["locality"] = clean_name(contact.get("locality_verbose") or contact.get("locality") or "")
            lat_v = _safe_float(contact.get("latitude") or contact.get("lat"))
            lng_v = _safe_float(contact.get("longitude") or contact.get("lng") or contact.get("lon"))
            if lat_v and lng_v:
                meta["lat"] = lat_v
                meta["lng"] = lng_v
    except Exception:
        pass
    return meta


def _extract_zomato_menulist(data: dict, dishes: list, seen: set):
    try:
        menus = (
            data.get("page_data", {})
            .get("order", {})
            .get("menuList", {})
            .get("menus", [])
        )
        for m_wrap in menus or []:
            menu_obj = m_wrap.get("menu") or m_wrap
            for c_wrap in (menu_obj.get("categories") or []):
                cat_obj = c_wrap.get("category") or c_wrap
                for i_wrap in (cat_obj.get("items") or []):
                    item = i_wrap.get("item") or i_wrap
                    if not isinstance(item, dict):
                        continue
                    if item.get("in_stock") is False or item.get("available") is False:
                        continue
                    name = clean_name(item.get("name") or "")
                    if not name or len(name) < 3:
                        continue
                    price = (
                        _parse_zomato_price(item.get("price"))
                        or _parse_zomato_price(item.get("min_price"))
                        or _parse_zomato_price(item.get("display_price"))
                        or _parse_zomato_price(item.get("default_price"))
                    )
                    if 15 <= price <= 5000:
                        key = name.lower()
                        if key not in seen:
                            seen.add(key)
                            dishes.append({"name": name, "price": price})
    except Exception:
        pass


def _walk_zomato_json(obj, dishes: list, seen: set):
    if isinstance(obj, dict):
        name = obj.get("name")
        if isinstance(name, str) and not obj.get("cuisines") and not obj.get("resId"):
            price = (
                _parse_zomato_price(obj.get("price"))
                or _parse_zomato_price(obj.get("min_price"))
                or _parse_zomato_price(obj.get("display_price"))
                or _parse_zomato_price(obj.get("default_price"))
            )
            if 15 <= price <= 5000:
                cleaned = clean_name(name)
                if len(cleaned) >= 3 and cleaned.lower() not in seen:
                    seen.add(cleaned.lower())
                    dishes.append({"name": cleaned, "price": price})
                    return
        for k, v in obj.items():
            if k.lower() in SKIP_MENU_KEYS:
                continue
            _walk_zomato_json(v, dishes, seen)
    elif isinstance(obj, list):
        for it in obj:
            _walk_zomato_json(it, dishes, seen)


def _is_valid_zomato_rest_slug(c_part: str, r_part: str) -> bool:
    if c_part in BAD_ZOMATO_CITY_SLUGS or c_part.endswith("-restaurants"):
        return False
    if r_part in BAD_ZOMATO_REST_SLUGS or r_part.endswith("-restaurants"):
        return False
    if any(r_part.startswith(p) for p in BAD_ZOMATO_REST_PREFIXES):
        return False
    if re.search(r"(?:restaurants|food|delivery|cafes|pubs|bars|dishes|places|eat|biryani|pizza|burger)-in-", r_part):
        return False
    return True


def _collect_zomato_outlets_from_json(
    obj,
    out_list: list,
    seen_urls: set,
    from_local_page: bool = False,
    ctx: dict = None,
):
    ctx = ctx or {}
    if isinstance(obj, dict):
        # Accumulate restaurant context from parent nodes (e.g., Zomato autoSuggest & getPage put name/locality in info, url in order.actionInfo)
        local_ctx = dict(ctx)
        info_node = obj.get("info") if isinstance(obj.get("info"), dict) else None
        src_node = info_node if (info_node and (info_node.get("name") or info_node.get("resId") or info_node.get("locality"))) else obj

        cand_name = src_node.get("name") or src_node.get("title") or obj.get("entityName") or ""
        if isinstance(cand_name, str) and cand_name.strip() and not obj.get("price") and not obj.get("default_price"):
            # Only treat as restaurant name if object looks like a restaurant card/suggestion
            if (
                src_node.get("resId") or src_node.get("cuisines") or src_node.get("locality")
                or obj.get("orderUrl") or obj.get("resUrl") or obj.get("clickUrl")
                or obj.get("actionInfo") or obj.get("order") or obj.get("entityType") == "restaurant"
                or obj.get("subtitle") or obj.get("subtext") or obj.get("subTitle")
            ):
                local_ctx["name"] = clean_name(cand_name)

        loc_field = src_node.get("locality")
        if isinstance(loc_field, dict):
            loc_str = loc_field.get("name") or loc_field.get("address") or ""
            if loc_str:
                local_ctx["locality"] = clean_name(loc_str)
        elif isinstance(loc_field, str) and loc_field.strip():
            local_ctx["locality"] = clean_name(loc_field)
        else:
            sub = obj.get("subtitle") or obj.get("subtext") or obj.get("subTitle") or src_node.get("subtitle") or ""
            if isinstance(sub, str) and sub.strip():
                local_ctx["locality"] = clean_name(sub)

        lat_v = _safe_float(src_node.get("latitude") or src_node.get("lat") or obj.get("latitude") or obj.get("lat"))
        lng_v = _safe_float(src_node.get("longitude") or src_node.get("lng") or src_node.get("lon") or obj.get("longitude") or obj.get("lng"))
        if lat_v and lng_v:
            local_ctx["lat"] = lat_v
            local_ctx["lng"] = lng_v

        dist_raw = obj.get("distance") or src_node.get("distance")
        if dist_raw is not None:
            dk = _parse_distance_km(dist_raw)
            if dk < 99.0:
                local_ctx["dist_km"] = dk

        # Check all candidate URL keys on this dict
        for u_key in ("orderUrl", "resUrl", "clickUrl", "pageUrl", "url"):
            res_url = obj.get(u_key)
            if not isinstance(res_url, str) or not res_url.strip():
                continue
            m = re.match(
                r"^(?:https?://(?:www\.)?zomato\.com)?/([a-z0-9-]+)/([a-z0-9-]+)(?:/(?:order|info|menu|book|reviews))?/?(?:\?.*)?$",
                res_url.strip(),
                flags=re.I,
            )
            if m:
                c_part, r_part = m.group(1).lower(), m.group(2).lower()
                if _is_valid_zomato_rest_slug(c_part, r_part):
                    clean = f"https://www.zomato.com/{c_part}/{r_part}/order"
                    if clean not in seen_urls:
                        seen_urls.add(clean)
                        out_list.append({
                            "url": clean,
                            "name": local_ctx.get("name", ""),
                            "locality": local_ctx.get("locality", ""),
                            "lat": local_ctx.get("lat"),
                            "lng": local_ctx.get("lng"),
                            "dist_km": local_ctx.get("dist_km", 99.0),
                            "from_local": from_local_page,
                            "is_guessed": False,
                        })
                    break

        for v in obj.values():
            if isinstance(v, (dict, list)):
                _collect_zomato_outlets_from_json(v, out_list, seen_urls, from_local_page, local_ctx)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_outlets_from_json(it, out_list, seen_urls, from_local_page, ctx)


def _decode_js_double_quoted(raw_inner: str) -> str:
    # Safe UTF-8 preserving JS string unescape (does NOT corrupt ₹ symbol!)
    try:
        return json.loads('"' + raw_inner + '"')
    except Exception:
        return raw_inner.replace('\\"', '"').replace("\\\\", "\\")


def _extract_zomato_menu_and_meta(text: str):
    dishes = []
    seen = set()
    meta = {"name": "", "locality": "", "lat": None, "lng": None, "is_open": True}
    if not text:
        return dishes, meta

    stripped = text.strip()
    if stripped.startswith("{"):
        try:
            parsed = json.loads(stripped)
            meta = _extract_zomato_rest_meta(parsed)
            z_offers, z_del, z_del_src, z_pack = _extract_zomato_offers_and_fees(parsed, 99.0)
            meta["offers"] = z_offers
            meta["delivery_fee"] = z_del if z_del_src == "live" else None
            meta["delivery_fee_source"] = z_del_src
            meta["packaging_fee"] = z_pack
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            return dishes, meta
        except Exception:
            pass

    m_state = re.search(r'window\.__PRELOADED_STATE__\s*=\s*JSON\.parse\("(.+?)"\);', text, flags=re.S)
    if m_state:
        try:
            unescaped = _decode_js_double_quoted(m_state.group(1))
            parsed = json.loads(unescaped)
            meta = _extract_zomato_rest_meta(parsed)
            z_offers, z_del, z_del_src, z_pack = _extract_zomato_offers_and_fees(parsed, 99.0)
            meta["offers"] = z_offers
            meta["delivery_fee"] = z_del if z_del_src == "live" else None
            meta["delivery_fee_source"] = z_del_src
            meta["packaging_fee"] = z_pack
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            if dishes:
                return dishes, meta
        except Exception:
            pass

    # HTML fallback (splits cleanly on every <h3>, unescapes HTML, skips section headings & promo/"for two" prices, handles ₹1,299)
    for chunk in re.split(r"(?=<h3\b)", text, flags=re.I)[1:]:
        mh = re.match(r"<h3[^>]*>(.*?)</h3>(.*)", chunk, flags=re.S | re.I)
        if not mh:
            continue
        raw_name = re.sub(r"<[^>]+>", " ", mh.group(1))
        name = clean_name(raw_name)
        if not name or len(name) < 3 or len(name) > 95 or name.lower() in seen:
            continue
        if re.match(r"^(?:best\s+in|recommended|bestsellers?|popular|trending|menu|categories|reviews?|photos?)\b", name, flags=re.I):
            continue
        raw_after = mh.group(2)[:650]
        snippet = html.unescape(re.sub(r"<[^>]+>", " ", raw_after))
        found_price = 0.0
        for pm in re.finditer(r"(?:₹|Rs\.?)\s*([\d,]+(?:\.\d+)?)(?![\d.,])", snippet, flags=re.I):
            before = snippet[max(0, pm.start() - 18):pm.start()].lower()
            after = snippet[pm.end():pm.end() + 20].lower()
            if re.search(r"\b(?:save|flat|upto|up\s+to|worth|above|min(?:imum)?|get|extra)\s*$", before):
                continue
            if re.match(r"^\s*(?:off|cashback|save|discount|for\s+two|on\s+orders?|above|min|worth|%)", after):
                continue
            try:
                p_val = float(pm.group(1).replace(",", ""))
            except Exception:
                continue
            if 15 <= p_val <= 5000:
                found_price = p_val
                break
        if found_price > 0:
            seen.add(name.lower())
            dishes.append({"name": name, "price": found_price})

    return dishes, meta


def _make_thread_session_getter(base_cookies: dict, proxy_url: str = ""):
    tls = threading.local()

    def get_sess():
        sess = getattr(tls, "session", None)
        if sess is None:
            sess = curl_requests.Session(impersonate="chrome")
            if proxy_url:
                sess.proxies = {"http": proxy_url, "https": proxy_url}
            for ck_name, ck_val in base_cookies.items():
                sess.cookies.set(ck_name, ck_val, domain=".zomato.com", path="/")
            tls.session = sess
        return sess

    return get_sess


def _run_zomato_session(
    dish: str,
    location: str,
    brand: str,
    area: str,
    lat: float,
    lng: float,
    target_areas: list,
    live_areas: list,
    live_cities: list,
    peer_entries: list,
    proxy_url: str = "",
    target_dishes: list = None,
) -> tuple:
    items = []
    city_slug = _resolve_initial_zomato_city_slug(location, live_cities)

    locality_slugs = _build_dynamic_locality_slugs(target_areas, live_areas, live_cities, area, location, city_slug)
    area_queries = _area_search_queries(target_areas, live_areas, area, location)

    warm_session = curl_requests.Session(impersonate="chrome")
    if proxy_url:
        warm_session.proxies = {"http": proxy_url, "https": proxy_url}

    addr_label = (target_areas[0] if target_areas else (live_areas[0] if live_areas else area)) or location
    if lat is not None and lng is not None:
        warm_session.cookies.set("lat", str(lat), domain=".zomato.com", path="/")
        warm_session.cookies.set("lon", str(lng), domain=".zomato.com", path="/")
        zloc_payload = urllib.parse.quote(json.dumps({
            "lat": lat,
            "lon": lng,
            "address": addr_label,
            "city_name": (city_slug or location or "india").replace("-", " ").title(),
        }))
        warm_session.cookies.set("zlocation", zloc_payload, domain=".zomato.com", path="/")

    html_csrf = ""
    warm_status = 0
    warm_err = ""
    warm_len = 0
    warm_title = ""
    page_city_id = None
    api_log = []
    disc_log = []
    stats_lock = threading.Lock()
    stats = {"menus_tried": 0, "menus_ok": 0, "d_dist": 0, "d_brand": 0, "d_dish": 0, "sample_dish": ""}
    req_timeout = 5 if proxy_url else 6

    def warm_city_page(slug_to_warm: str):
        nonlocal warm_status, warm_len, warm_title, city_slug, page_city_id, html_csrf, warm_err
        if not slug_to_warm:
            return
        try:
            warm = warm_session.get(
                f"https://www.zomato.com/{slug_to_warm}/delivery",
                headers={"Accept-Language": "en-IN,en;q=0.9"},
                timeout=5,
            )
            warm_status = warm.status_code
            warm_body = warm.text or ""
            warm_len = len(warm_body)
            m_title = re.search(r"<title[^>]*>(.*?)</title>", warm_body, flags=re.I | re.S)
            if m_title:
                warm_title = re.sub(r"\s+", " ", m_title.group(1)).strip()[:40]
            page_meta = _extract_zomato_page_meta(warm_body, str(warm.url), slug_to_warm)
            if page_meta["city_slug"]:
                city_slug = page_meta["city_slug"]
            if page_meta["city_id"]:
                page_city_id = page_meta["city_id"]
            if page_meta["csrf"]:
                html_csrf = page_meta["csrf"]
        except Exception as e:
            warm_status = -1
            warm_err = str(e)[:100]

    warm_city_page(city_slug)

    # Fallback CSRF token fetch if page didn't expose one
    if not html_csrf and not warm_session.cookies.get("csrf") and warm_status not in (403, 429, -1):
        try:
            cr = warm_session.get(
                "https://www.zomato.com/webroutes/auth/csrf",
                headers={"Accept": "application/json, text/plain, */*", "Referer": f"https://www.zomato.com/{city_slug or 'india'}/delivery"},
                timeout=2.5,
            )
            if cr.status_code == 200 and cr.text.strip().startswith("{"):
                html_csrf = json.loads(cr.text).get("csrf") or html_csrf
        except Exception:
            pass

    is_blocked = warm_status in (403, 429, -1) or (warm_status == 200 and warm_len < 15000)

    if is_blocked and warm_status in (403, 429) and not proxy_url:
        try:
            probe = curl_requests.get(
                "https://www.zomato.com/webroutes/location/search?q=india",
                headers={"Accept": "application/json, text/plain, */*", "Referer": "https://www.zomato.com/"},
                impersonate="safari15_5",
                timeout=3.5,
            )
            if probe.status_code != 200 or "locationSuggestions" not in (probe.text or ""):
                return items, warm_status, f"blocked_probe_{probe.status_code} len={warm_len} title={warm_title!r}", True
            is_blocked = False
        except Exception as e:
            return items, warm_status, f"blocked_probe_err_{str(e)[:60]} len={warm_len}", True

    # Snapshot cookies for thread-safe per-worker sessions
    base_cookies = dict(warm_session.cookies.items()) if hasattr(warm_session.cookies, "items") else {}
    get_thread_session = _make_thread_session_getter(base_cookies, proxy_url)

    def record_log(bucket: list, url: str, tag: str, cap: int = 6):
        path = urllib.parse.urlparse(url).path
        with stats_lock:
            if len(bucket) < cap:
                bucket.append(f"{path}:{tag}")

    def z_get(url: str, is_api: bool = False, is_disc: bool = False, use_warm: bool = False) -> str:
        sess = warm_session if use_warm else get_thread_session()
        csrf_tok = sess.cookies.get("csrf") or sess.cookies.get("csrftoken") or html_csrf
        headers = {
            "Accept": "application/json, text/plain, */*" if is_api else "text/html,application/xhtml+xml,*/*",
            "Accept-Language": "en-IN,en;q=0.9",
            "Referer": f"https://www.zomato.com/{city_slug or 'india'}/delivery",
        }
        if is_api:
            headers["x-requested-with"] = "XMLHttpRequest"
            if csrf_tok:
                headers["x-zomato-csrft"] = csrf_tok
        target_log = disc_log if is_disc else api_log
        try:
            r = sess.get(url, headers=headers, timeout=req_timeout)
            if r.status_code == 403 and not is_api and not proxy_url:
                r = curl_requests.get(url, headers=headers, impersonate="safari15_5", timeout=req_timeout)
            if r.status_code != 200:
                record_log(target_log, url, str(r.status_code))
                return ""
            txt = r.text or ""
            stripped = txt.strip()
            if is_api and not stripped.startswith(("{", "[")):
                record_log(target_log, url, f"html({len(txt)})")
                return ""
            return txt
        except Exception as e:
            record_log(target_log, url, f"err({type(e).__name__})")
            return ""

    # Step 1: Smart All-India Zomato Location Resolution (prefers SUBZONE over CITY!)
    city_id = page_city_id
    entity_id = page_city_id
    entity_type = "city"
    loc_label = ""
    loc_ok = False
    best_city_fallback = None

    cache_key = (round(lat, 2), round(lng, 2), tuple(q.lower() for q in area_queries[:3])) if (lat is not None and lng is not None) else None
    cached_loc = None
    if cache_key:
        with _ZOMATO_LOC_CACHE_LOCK:
            entry = _ZOMATO_LOC_CACHE.get(cache_key)
            if entry and (time.time() - entry["ts"] < 3600):
                cached_loc = entry["data"]

    if cached_loc:
        city_id = cached_loc["city_id"] or city_id
        entity_id = cached_loc["entity_id"] or entity_id
        entity_type = cached_loc["entity_type"] or entity_type
        loc_label = cached_loc["loc_label"]
        if cached_loc["city_slug"]:
            city_slug = cached_loc["city_slug"]
        loc_ok = True
    else:
        for aq in area_queries:
            lq = f"https://www.zomato.com/webroutes/location/search?q={urllib.parse.quote(aq)}"
            loc_raw = z_get(lq, is_api=True, is_disc=True, use_warm=True)
            if not loc_raw or not loc_raw.strip().startswith("{"):
                continue
            try:
                loc_data = json.loads(loc_raw)
                sugs = loc_data.get("locationSuggestions") or loc_data.get("suggestions") or []
                cand = _pick_best_zomato_location(sugs, aq, lat, lng)
                if not cand:
                    continue
                e_t = (cand.get("entity_type") or cand.get("location_type") or "").lower()
                sz_id = int(cand.get("delivery_subzone_id") or 0)
                is_subzone = (e_t in ("delivery_subzone", "subzone") or sz_id > 0)
                if is_subzone:
                    loc_ok = True
                    city_id = cand.get("city_id") or cand.get("cityId") or city_id
                    entity_id = sz_id if sz_id > 0 else (cand.get("entity_id") or cand.get("entityId") or entity_id)
                    entity_type = "subzone" if sz_id > 0 else e_t
                    loc_label = clean_name(cand.get("entity_title") or cand.get("display_title") or "")
                    derived_c = _extract_city_slug_from_loc_obj(cand)
                    if derived_c:
                        city_slug = derived_c
                    break
                elif best_city_fallback is None:
                    best_city_fallback = cand
            except Exception:
                pass

        if not loc_ok and best_city_fallback:
            loc_ok = True
            city_id = best_city_fallback.get("city_id") or best_city_fallback.get("cityId") or city_id
            entity_id = best_city_fallback.get("entity_id") or best_city_fallback.get("entityId") or entity_id
            entity_type = best_city_fallback.get("entity_type") or entity_type
            loc_label = clean_name(best_city_fallback.get("entity_title") or best_city_fallback.get("display_title") or "")
            derived_c = _extract_city_slug_from_loc_obj(best_city_fallback)
            if derived_c:
                city_slug = derived_c

        if loc_ok and cache_key:
            with _ZOMATO_LOC_CACHE_LOCK:
                if len(_ZOMATO_LOC_CACHE) > 500:
                    _ZOMATO_LOC_CACHE.clear()
                _ZOMATO_LOC_CACHE[cache_key] = {
                    "ts": time.time(),
                    "data": {
                        "city_id": city_id,
                        "entity_id": entity_id,
                        "entity_type": entity_type,
                        "loc_label": loc_label,
                        "city_slug": city_slug,
                    },
                }

    # Re-warm if initial city slug failed or changed after location/search (e.g. Swiggy empty & user entered "Om Nagar")
    if loc_ok and city_slug and (warm_status in (404, 0) or warm_len < 15000):
        cand_city = city_slug
        if cand_city:
            warm_city_page(cand_city)
            base_cookies = dict(warm_session.cookies.items()) if hasattr(warm_session.cookies, "items") else base_cookies
            get_thread_session = _make_thread_session_getter(base_cookies, proxy_url)

    if not city_slug:
        return items, warm_status, "no_city_slug", is_blocked

    if loc_label:
        for ls in reversed(_expand_area_text_to_slugs(loc_label)):
            if ls not in locality_slugs:
                locality_slugs.insert(0, ls)

    # Re-prioritize city slug options: confirmed Zomato city_slug FIRST, then Swiggy live_cities
    city_slug_options = _dedupe_slugs(
        [city_slug]
        + [_sanitize_city_slug(lc, brand) for lc in (live_cities or [])]
        + [_sanitize_city_slug(location, brand)]
    )[:3]

    ta_parts = [p.strip() for ta in (target_areas or [])[:2] for p in str(ta).split(",") if p.strip()]
    top_loc_texts = _dedupe_texts(
        [loc_label]
        + ta_parts[:2]
        + [s.replace("-", " ") for s in locality_slugs[:2]]
    )[:3] or [location]

    def fetch_discovery_raw(task_tuple):
        kind, url_or_path, is_local = task_tuple
        if kind == "suggest":
            raw = z_get(url_or_path, is_api=True, is_disc=True)
        else:
            enc_path = urllib.parse.quote(url_or_path)
            raw = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={enc_path}", is_api=True, is_disc=True)
        return kind, url_or_path, is_local, raw

    def make_suggest_url(sq: str) -> str:
        params = f"q={urllib.parse.quote(sq)}"
        if lat is not None and lng is not None:
            params += f"&lat={lat}&lon={lng}"
        if city_id:
            params += f"&cityId={city_id}"
        if entity_id:
            params += f"&entityType={urllib.parse.quote(str(entity_type))}&entityId={entity_id}"
        return f"https://www.zomato.com/webroutes/search/autoSuggest?{params}"

    # Step 2: Parallel Discovery (searches real Swiggy areas like "Vasai West" & "Vasai"!)
    brand_tasks = []
    gen_tasks = []

    if brand:
        for lt in top_loc_texts:
            brand_tasks.append(("suggest", make_suggest_url(f"{brand} {lt}".strip()), True))
        brand_tasks.append(("suggest", make_suggest_url(brand), True))
        q_b = urllib.parse.quote(brand)
        for loc_s in locality_slugs[:2]:
            brand_tasks.append(("page", f"/{city_slug}/{loc_s}-restaurants?q={q_b}", True))
        brand_tasks.append(("page", f"/{city_slug}/restaurants?q={q_b}", False))

    gen_tasks.append(("suggest", make_suggest_url(f"{dish} {top_loc_texts[0]}".strip()), True))
    gen_tasks.append(("suggest", make_suggest_url(dish), True))
    q_d = urllib.parse.quote(dish)
    for loc_s in locality_slugs[:2]:
        gen_tasks.append(("page", f"/{city_slug}/{loc_s}-restaurants?q={q_d}", True))

    brand_outlets = []
    seen_brand_urls = set()
    general_outlets = []
    seen_gen_urls = set()
    disc_sample = ""

    all_tasks = [("b", t) for t in brand_tasks] + [("g", t) for t in gen_tasks]
    if all_tasks:
        with ThreadPoolExecutor(max_workers=8) as pool:
            disc_results = list(pool.map(lambda x: (x[0], fetch_discovery_raw(x[1])), all_tasks))
        for bucket, (_kind, _src_u, is_local, raw) in disc_results:
            if not raw or not raw.strip().startswith("{"):
                continue
            try:
                parsed = json.loads(raw)
                if not disc_sample and _kind == "suggest":
                    disc_sample = f"{list(parsed.keys())[:4]} len={len(raw)}"
                if bucket == "b":
                    _collect_zomato_outlets_from_json(parsed, brand_outlets, seen_brand_urls, from_local_page=is_local)
                else:
                    _collect_zomato_outlets_from_json(parsed, general_outlets, seen_gen_urls, from_local_page=is_local)
            except Exception:
                pass

    real_gen_count = len(general_outlets)

    # Generate smart peer guesses using Swiggy's real nearby brands + their real localities!
    for pe in (peer_entries or [])[:6]:
        pb_name = pe["name"]
        pb_loc = pe.get("locality") or ""
        pb_slug_loc = pe.get("slug_locality") or ""
        pb_slugs = _brand_slug_variants(pb_name)
        if not pb_slugs:
            continue
        loc_options = _dedupe_slugs(
            _expand_area_text_to_slugs(pb_loc)[:2]
            + _expand_area_text_to_slugs(pb_slug_loc)[:2]
            + locality_slugs[:2]
        )[:3]
        for c_sl in city_slug_options[:1]:
            for loc_s in loc_options:
                u = f"https://www.zomato.com/{c_sl}/{pb_slugs[0]}-{loc_s}/order"
                if u not in seen_gen_urls:
                    seen_gen_urls.add(u)
                    general_outlets.append({
                        "url": u,
                        "name": pb_name,
                        "locality": pb_loc,
                        "lat": None,
                        "lng": None,
                        "dist_km": 99.0,
                        "from_local": True,
                        "is_peer": True,
                        "is_guessed": True,
                    })

    def url_locality_rank(outlet_dict) -> int:
        slug_body = _extract_zomato_rest_slug(outlet_dict["url"])
        loc_text = clean_name(outlet_dict.get("locality") or "").lower()
        for idx_l, ls in enumerate(locality_slugs):
            ls_words = ls.replace("-", " ")
            if slug_body.endswith(f"-{ls}") or f"-{ls}-" in slug_body:
                return idx_l
            if loc_text and len(ls_words) >= 4 and ls_words in loc_text:
                return idx_l
        return 50

    def outlet_proximity_score(outlet_dict) -> tuple:
        loc_rank = url_locality_rank(outlet_dict)
        gps_dist = outlet_dict.get("dist_km", 99.0)
        if lat is not None and lng is not None and outlet_dict.get("lat") and outlet_dict.get("lng"):
            gps_dist = round(_haversine_km(lat, lng, outlet_dict["lat"], outlet_dict["lng"]), 2)
        is_far = 1 if (gps_dist != 99.0 and gps_dist > MAX_DELIVERY_KM) else 0
        is_guessed = 1 if outlet_dict.get("is_guessed") else 0
        has_suffix_num = 1 if re.search(r"-\d+(?:-[a-z]|$)", outlet_dict["url"].split("/order")[0]) else 0
        # Sort: real outlets matching locality / close GPS FIRST!
        eff_dist = gps_dist if gps_dist != 99.0 else (1.0 + loc_rank * 0.4 if loc_rank < 12 else 50.0)
        return (is_far, is_guessed, 0 if loc_rank < 12 else 1, round(eff_dist, 1), has_suffix_num, loc_rank)

    def fetch_outlet_menu(store_url: str) -> dict:
        order_path = urllib.parse.urlparse(store_url).path
        enc_order = urllib.parse.quote(order_path)
        raw_data = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={enc_order}", is_api=True)
        is_blocked_msg = bool(raw_data and "does not deliver" in raw_data.lower())
        all_dishes, meta = _extract_zomato_menu_and_meta(raw_data) if raw_data else ([], {})
        if not all_dishes:
            raw_html = z_get(store_url, is_api=False)
            if raw_html and "does not deliver" in raw_html.lower():
                is_blocked_msg = True
            all_dishes, meta_h = _extract_zomato_menu_and_meta(raw_html) if raw_html else ([], {})
            if meta_h.get("lat") and not meta.get("lat"):
                meta = meta_h

        with stats_lock:
            stats["menus_tried"] += 1
            if all_dishes:
                stats["menus_ok"] += 1
                if not stats["sample_dish"]:
                    stats["sample_dish"] = all_dishes[0]["name"][:28]

        dist_km = 99.0
        if lat is not None and lng is not None and meta.get("lat") and meta.get("lng"):
            dist_km = round(_haversine_km(lat, lng, meta["lat"], meta["lng"]), 2)
        return {
            "url": store_url,
            "dishes": all_dishes,
            "is_blocked": is_blocked_msg,
            "is_open": meta.get("is_open", True),
            "meta": meta,
            "dist_km": dist_km,
        }

    # Step 3: Target Brand Lookup (real b_out URLs + smart locality guesses)
    if brand:
        b_variants = _brand_slug_variants(brand)
        candidate_objs = []
        seen_c = set()

        for o in brand_outlets:
            slug_part = _extract_zomato_rest_slug(o["url"])
            url_brand_ok = any(slug_part.startswith(bv + "-") or slug_part == bv for bv in b_variants)
            name_brand_ok = bool(o.get("name") and _is_exact_brand_match(o["name"], brand))
            if (url_brand_ok or name_brand_ok) and o["url"] not in seen_c:
                # Only reject name mismatch when URL slug itself didn't start with brand (still blocks clones like "mario-pizza-hut")
                if not url_brand_ok and o.get("name") and not _is_exact_brand_match(o["name"], brand):
                    continue
                seen_c.add(o["url"])
                candidate_objs.append(o)

        # Smart fallback guesses: try full brand slugs across top localities BEFORE stripped brand slugs
        for c_sl in city_slug_options[:1]:
            for bv_idx, bv in enumerate(b_variants):
                for loc_s in locality_slugs[:10]:
                    u = f"https://www.zomato.com/{c_sl}/{bv}-{loc_s}/order"
                    if u not in seen_c:
                        seen_c.add(u)
                        candidate_objs.append({
                            "url": u, "name": "", "locality": loc_s.replace("-", " "),
                            "lat": None, "lng": None, "dist_km": 99.0, "is_guessed": True,
                            "is_alt_brand": bv_idx > 0,
                        })

        candidate_objs.sort(key=lambda o: (1 if o.get("is_alt_brand") else 0,) + outlet_proximity_score(o))
        real_objs = [c for c in candidate_objs if not c.get("is_guessed")]
        guessed_objs = [c for c in candidate_objs if c.get("is_guessed")]
        ordered_urls = [c["url"] for c in (real_objs[:10] + guessed_objs[:10])]

        with ThreadPoolExecutor(max_workers=8) as pool:
            fetched_list = list(pool.map(fetch_outlet_menu, ordered_urls))

        valid_outlets = []
        for res in fetched_list:
            store_url = res["url"]
            all_dishes = res["dishes"]
            is_blocked_msg = res["is_blocked"]
            is_open = res["is_open"]
            meta = res["meta"]
            dist_km = res["dist_km"]

            if not all_dishes:
                continue
            if dist_km != 99.0 and dist_km > MAX_DELIVERY_KM:
                stats["d_dist"] += 1
                continue

            actual_name = meta.get("name") or ""
            if actual_name and not _is_exact_brand_match(actual_name, brand):
                stats["d_brand"] += 1
                continue

            matches = filter_matching_dishes(all_dishes, dish, name_key="name")
            if not matches:
                stats["d_dish"] += 1
                continue

            matches.sort(key=lambda x: (_swiggy_twin_rank(x["name"], target_dishes), dish_rank_key(x["name"], dish, x["price"])))
            loc_rank = url_locality_rank({"url": store_url, "locality": meta.get("locality") or ""})
            disp_loc = meta.get("locality") or loc_label
            if not disp_loc:
                slug_body = _extract_zomato_rest_slug(store_url)
                for ls in locality_slugs:
                    if ls in slug_body:
                        disp_loc = ls.replace("-", " ").title()
                        break

            base_brand = actual_name or format_brand_display(brand)
            disp_brand = format_rest_with_locality(base_brand, disp_loc)

            valid_outlets.append({
                "rank": (0 if is_open else 1, 1 if is_blocked_msg else 0, round(dist_km, 1), loc_rank),
                "disp_brand": disp_brand,
                "locality": disp_loc,
                "dist_km": dist_km,
                "is_open": is_open,
                "store_url": store_url,
                "offers": meta.get("offers") or [],
                "delivery_fee": meta.get("delivery_fee") if meta.get("delivery_fee") is not None else _estimate_delivery_fee(dist_km, "Zomato"),
                "delivery_fee_source": meta.get("delivery_fee_source") if meta.get("delivery_fee") is not None else "est",
                "packaging_fee": meta.get("packaging_fee", DEFAULT_PACKAGING_FEE),
                "matches": matches[:10],
            })

        if valid_outlets:
            valid_outlets.sort(key=lambda p: p["rank"])
            chosen = valid_outlets[0]
            for best in chosen["matches"]:
                exact_name = clean_name(best["name"])
                items.append({
                    "app": "Zomato",
                    "query_dish": dish,
                    "restaurant": chosen["disp_brand"],
                    "locality": chosen["locality"],
                    "dish_name": exact_name,
                    "base_price": best["price"],
                    "delivery_fee": chosen["delivery_fee"],
                    "delivery_fee_source": chosen["delivery_fee_source"],
                    "packaging_fee": chosen["packaging_fee"],
                    "platform_fee": ZOMATO_PLATFORM_FEE,
                    "discount": 0,
                    "offers": chosen["offers"],
                    "distance_km": chosen["dist_km"],
                    "is_open": chosen["is_open"],
                    "url": build_zomato_order_url(chosen["store_url"], exact_name),
                })

    # Map Swiggy competitor brands -> their chosen dish so Zomato matches the exact same dish when possible
    peer_dish_map = {}
    for pe in (peer_entries or []):
        pk = canonical_brand_key(pe.get("name") or "")
        pd = clean_name(pe.get("dish") or "")
        if pk and pd:
            peer_dish_map.setdefault(pk, []).append(pd)

    # Step 4: Other Local Zomato Restaurants (within MAX_DELIVERY_KM)
    if general_outlets:
        organic_list = [o for o in general_outlets if not o.get("is_peer")]
        peer_list = [o for o in general_outlets if o.get("is_peer")]
        organic_list.sort(key=outlet_proximity_score)

        to_check = []
        seen_rest = {canonical_brand_key(it["restaurant"]) for it in items}
        if brand:
            seen_rest.add(canonical_brand_key(brand))

        def enqueue_outlets(pool_objs, cap):
            added = 0
            for out_obj in pool_objs:
                if (
                    not out_obj.get("is_peer")
                    and not out_obj.get("from_local")
                    and url_locality_rank(out_obj) == 50
                    and out_obj.get("lat") is None
                    and out_obj.get("dist_km", 99.0) == 99.0
                ):
                    continue
                store_url = out_obj["url"]
                slug_part = _extract_zomato_rest_slug(store_url)
                rest_title = out_obj["name"] or clean_name(re.sub(r"-\d+$", "", slug_part).replace("-", " ").title())
                r_key = canonical_brand_key(rest_title)
                if not r_key or r_key in seen_rest:
                    continue
                if brand and _is_exact_brand_match(rest_title, brand):
                    continue
                seen_rest.add(r_key)
                to_check.append((store_url, rest_title))
                added += 1
                if added >= cap:
                    break

        # Balance real Zomato organic results AND known nearby Swiggy competitor brands!
        enqueue_outlets(peer_list, 5)
        enqueue_outlets(organic_list, 9)

        if to_check:
            with ThreadPoolExecutor(max_workers=10) as pool:
                fetched_gen = list(pool.map(lambda pair: (pair[1], fetch_outlet_menu(pair[0])), to_check[:14]))
            for rest_title, res in fetched_gen:
                dishes_found = res["dishes"]
                meta = res["meta"]
                dist_km = res["dist_km"]
                store_url = res["url"]
                is_open = res["is_open"]

                if not dishes_found:
                    continue
                if dist_km != 99.0 and dist_km > MAX_DELIVERY_KM:
                    stats["d_dist"] += 1
                    continue
                matches = filter_matching_dishes(dishes_found, dish, name_key="name")
                if matches:
                    peer_d = peer_dish_map.get(canonical_brand_key(meta.get("name") or rest_title), [])
                    matches.sort(key=lambda x: (_swiggy_twin_rank(x["name"], peer_d), dish_rank_key(x["name"], dish, x["price"])))
                    best = matches[0]
                    final_title = meta.get("name") or rest_title
                    if brand and _is_exact_brand_match(final_title, brand):
                        continue
                    disp_loc = meta.get("locality") or ""
                    final_title = format_rest_with_locality(final_title, disp_loc)
                    z_del_f = meta.get("delivery_fee") if meta.get("delivery_fee") is not None else _estimate_delivery_fee(dist_km, "Zomato")
                    z_del_s = meta.get("delivery_fee_source") if meta.get("delivery_fee") is not None else "est"
                    items.append({
                        "app": "Zomato",
                        "query_dish": dish,
                        "restaurant": final_title,
                        "locality": disp_loc,
                        "dish_name": best["name"],
                        "base_price": best["price"],
                        "delivery_fee": z_del_f,
                        "delivery_fee_source": z_del_s,
                        "packaging_fee": meta.get("packaging_fee", DEFAULT_PACKAGING_FEE),
                        "platform_fee": ZOMATO_PLATFORM_FEE,
                        "discount": 0,
                        "offers": meta.get("offers") or [],
                        "distance_km": dist_km,
                        "is_open": is_open,
                        "url": build_zomato_order_url(store_url, best["name"]),
                    })
                else:
                    stats["d_dish"] += 1

    diag = (
        f"len={warm_len} csrf={bool(html_csrf)} loc_ok={loc_ok} "
        f"city={city_slug}/cid={city_id}/ent={entity_type}:{entity_id} loc_lbl={loc_label!r} "
        f"slugs={locality_slugs[:6]} b_out={len(brand_outlets)} b_kept={len(real_objs) if brand else 0} "
        f"b_urls={[_extract_zomato_rest_slug(c['url']) for c in (real_objs[:3] if brand else [])]} g_real={real_gen_count} "
        f"menus={stats['menus_ok']}/{stats['menus_tried']} "
        f"drops(dist={stats['d_dist']},brand={stats['d_brand']},dish={stats['d_dish']}) "
        f"disc={disc_log} disc_s={disc_sample!r} errs={api_log[:4]}"
    )
    if warm_err:
        diag += f" warm_err={warm_err}"
    return items, warm_status, diag, is_blocked


def _fetch_zomato_sync(
    dish: str,
    location: str,
    brand: str,
    area: str,
    lat: float = None,
    lng: float = None,
    target_areas: list = None,
    live_areas: list = None,
    live_cities: list = None,
    peer_entries: list = None,
    target_dishes: list = None,
):
    items, warm_status, warm_diag, is_blocked = _run_zomato_session(
        dish, location, brand, area, lat, lng, target_areas, live_areas, live_cities, peer_entries,
        proxy_url="", target_dishes=target_dishes
    )
    print(f"Zomato direct attempt: status={warm_status}, items={len(items)}, blocked={is_blocked}, {warm_diag}")

    if not items and is_blocked:
        proxy_url = _get_working_zomato_proxy()
        if proxy_url:
            items, p_status, p_diag, _ = _run_zomato_session(
                dish, location, brand, area, lat, lng, target_areas, live_areas, live_cities, peer_entries,
                proxy_url=proxy_url, target_dishes=target_dishes
            )
            print(f"Zomato proxy attempt ({proxy_url}): status={p_status}, items={len(items)}, {p_diag}")
        else:
            print("Zomato proxy attempt: no live proxy available")

    return items


# ---------------- MAIN DYNAMIC RUNNER ----------------
async def fetch_all_prices(dish: str, location: str, brand: str = "", lat=None, lng=None, area: str = ""):
    lat_f = _safe_float(lat)
    lng_f = _safe_float(lng)
    if lat_f is None or lng_f is None:
        return []

    dish_c = clean_name(dish)
    brand_c = strip_locality_tag(clean_name(brand))
    area_c = clean_name(area or location)
    loc_c = clean_name(location)
    if not loc_c and area_c:
        loc_c = clean_name(area_c.split(",")[-1])
    if not dish_c:
        return []

    swiggy_res, live_areas, live_cities = await asyncio.to_thread(
        _fetch_swiggy_sync, dish_c, loc_c, brand_c, lat_f, lng_f, area_c
    )

    target_areas = []
    target_dishes = []
    peer_entries = []
    seen_pb = set()

    for it in (swiggy_res or []):
        base_r = strip_locality_tag(it.get("restaurant", ""))
        loc_r = clean_name(it.get("locality") or "")
        slug_loc_r = clean_name(it.get("slug_locality") or "")
        d_name = clean_name(it.get("dish_name") or "")
        if not base_r:
            continue
        if brand_c and _is_exact_brand_match(base_r, brand_c):
            if d_name and d_name.lower() not in [x.lower() for x in target_dishes]:
                target_dishes.append(d_name)
            for cand_loc in (loc_r, slug_loc_r):
                if cand_loc and cand_loc.lower() not in [x.lower() for x in target_areas]:
                    target_areas.append(cand_loc)
            continue
        ck = canonical_brand_key(base_r)
        if ck and ck not in seen_pb:
            seen_pb.add(ck)
            peer_entries.append({"name": base_r, "locality": loc_r, "slug_locality": slug_loc_r, "dish": d_name})
        if len(peer_entries) >= 6:
            break

    zomato_res = await asyncio.to_thread(
        _fetch_zomato_sync,
        dish_c,
        loc_c,
        brand_c,
        area_c,
        lat_f,
        lng_f,
        target_areas,
        live_areas,
        live_cities,
        peer_entries,
        target_dishes,
    )

    combined = (swiggy_res or []) + (zomato_res or [])
    print(
        f"Live HTTP results ({area_c} | cities={live_cities} | target_areas={target_areas} @ {lat_f},{lng_f}): "
        f"Swiggy={len(swiggy_res or [])}, Zomato={len(zomato_res or [])}"
    )
    return combined
