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


def dish_rank_key(dish_name: str, user_query: str, price: float, dist_km: float = 0.0, is_open: bool = True) -> tuple:
    cov, matched, total = compute_query_coverage(dish_name, user_query)
    missing = max(0, total - matched)
    is_combo = 1 if _is_multipack_or_combo(dish_name, user_query) else 0

    d_clean = re.sub(r"[^a-z0-9\s]", " ", clean_highlight_phrase(dish_name).lower()).strip()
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

    # First priority: real Swiggy target brand areaNames + their base names (e.g. "Vasai West", "Vasai")
    for ta in (target_areas or []):
        push_q(ta)
        words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", " ", ta).split() if w]
        base = " ".join(w for w in words if w.lower() not in DIRECTION_WORDS and w.lower() != "road")
        if base and base.lower() != ta.lower():
            push_q(base)

    # Second priority: top Swiggy nearby restaurant areaNames
    for la in (live_areas or [])[:4]:
        push_q(la)
        words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", " ", la).split() if w]
        base = " ".join(w for w in words if w.lower() not in DIRECTION_WORDS and w.lower() != "road")
        if base and base.lower() != la.lower():
            push_q(base)

    # Third priority: user-provided area segments & location
    for seg in (area or "").split(","):
        push_q(seg)
    if location:
        push_q(location)

    return queries[:8]
