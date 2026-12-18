import asyncio
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from difflib import SequenceMatcher
import gzip
import http.cookiejar
import json
import math
import os
import random
import re
import time
import urllib.parse
import urllib.request
from curl_cffi import requests as curl_requests

from matcher import brands_are_same, canonical_brand_key, strip_locality_tag, AMBIGUOUS_BRAND_WORDS

MAX_DELIVERY_KM = 8.0

ZOMATO_CITY_IDS = {
    "ncr": 1, "delhi": 1, "kolkata": 2, "mumbai": 3, "bangalore": 4,
    "bengaluru": 4, "pune": 5, "hyderabad": 6, "chennai": 7, "lucknow": 8,
    "kochi": 9, "jaipur": 10, "ahmedabad": 11, "chandigarh": 12, "goa": 13,
    "indore": 14, "nashik": 16, "ludhiana": 20, "guwahati": 21, "amritsar": 22,
    "kanpur": 23, "prayagraj": 24, "aurangabad": 25, "bhopal": 26, "ranchi": 27,
    "visakhapatnam": 28, "bhubaneswar": 29, "coimbatore": 30, "mangalore": 31,
    "vadodara": 32, "nagpur": 33, "agra": 34, "dehradun": 35, "mysore": 36,
    "puducherry": 37, "surat": 38, "varanasi": 39, "patna": 40,
}

TOWN_SPELLING_ALIASES = {
    "umargam": ["umbergaon", "umergaon"],
    "umbergaon": ["umargam", "umergaon"],
    "umergaon": ["umargam", "umbergaon"],
    "bengaluru": ["bangalore"],
    "bangalore": ["bengaluru"],
    "gurugram": ["gurgaon"],
    "gurgaon": ["gurugram"],
    "vadodara": ["baroda"],
    "baroda": ["vadodara"],
    "mysuru": ["mysore"],
    "mysore": ["mysuru"],
    "mangaluru": ["mangalore"],
    "mangalore": ["mangaluru"],
    "belagavi": ["belgaum"],
    "belgaum": ["belagavi"],
    "kochi": ["cochin"],
    "puducherry": ["pondicherry"],
}

STOPWORDS = {"and", "the", "for", "with", "of", "in", "on", "to", "a", "an", "by"}
NON_VEG_WORDS = {"chicken", "mutton", "egg", "fish", "prawn", "meat", "keema", "pepperoni", "sausage", "bacon", "ham", "nonveg"}

MULTIPACK_RE = re.compile(
    r"(?:^\s*\d+\s+[a-z]|\b\d+\s*(?:x|pcs?|pieces?|pack|packs|set|nos?)\b|\b(?:pack|set|buy|get)\s+\d+|\+|&|\b(?:combo|meal|feast|bucket|platter|hamper|party|duo|trio|doubles|box\s+of)\b)",
    flags=re.I,
)

NON_AREA_TOKENS = {
    "east", "west", "north", "south", "road", "marg", "lane", "street", "nagar",
    "colony", "sector", "phase", "block", "area", "mall", "plaza", "tower",
    "opp", "near", "main", "new", "old", "upper", "lower", "central", "city",
    "town", "locality", "station", "railway", "chowk", "circle", "cross", "gate",
    "college", "university", "hospital", "garden", "park", "complex", "building",
    "chawl", "society", "residency", "heights", "hights", "square", "center",
    "centre", "vihar", "pada", "hill", "corner", "drive", "point", "india",
    "maharashtra", "gujarat", "karnataka", "delhi", "tamil", "nadu",
    "telangana", "bengal", "pradesh", "rajasthan", "kerala", "punjab", "haryana",
}

JOINABLE_SUFFIXES = {"gate", "baug", "bagh", "wadi", "puri", "nagar", "ganj", "chowk", "bazar", "bazaar"}

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

_CACHED_ZOMATO_PROXY = {"url": "", "ts": 0.0}


def _haversine_km(lat1, lng1, lat2, lng2) -> float:
    r = 6371.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def clean_name(text: str) -> str:
    text = re.sub(r"\s+", " ", text or "").strip()
    return text.rstrip(".,- ")


def _sanitize_city_slug(raw_slug: str, brand: str = "") -> str:
    s = re.sub(r"[^a-z0-9-]+", "-", (raw_slug or "").lower().strip()).strip("-")
    if not s:
        return ""
    s = re.sub(
        r"-(dominos|domino|kfc|mcdonalds|mcd|burger-king|pizza-hut|subway|la-pinoz|wow-momo|behrouz|starbucks|delivery|store|outlet)$",
        "",
        s,
    ).strip("-")
    if brand:
        b_tok = re.sub(r"[^a-z0-9]+", "-", brand.lower().strip()).strip("-").split("-")[0]
        if len(b_tok) >= 4 and s.endswith("-" + b_tok):
            s = s[: -(len(b_tok) + 1)].strip("-")
    return s


def _expand_town_spellings(slug_list: list) -> list:
    out = []
    for s in slug_list:
        clean = re.sub(r"[^a-z0-9-]+", "-", (s or "").lower().strip()).strip("-")
        if not clean:
            continue
        if clean not in out:
            out.append(clean)
        for alias in TOWN_SPELLING_ALIASES.get(clean, []):
            if alias not in out:
                out.append(alias)
    return out


def format_rest_with_locality(rest_name: str, locality: str) -> str:
    r = clean_name(rest_name)
    loc = clean_name(locality)
    if not loc or "(" in r or loc.lower() in r.lower():
        return r
    return f"{r} ({loc})"


def format_brand_display(brand: str) -> str:
    words = (brand or "").strip().split()
    out = []
    for w in words:
        if any(c.isupper() for c in w):
            out.append(w)
        else:
            out.append(w[0].upper() + w[1:] if w else "")
    return " ".join(out)


def clean_highlight_phrase(dish_name: str) -> str:
    t = re.sub(r"\[.*?\]|\(.*?\)", "", dish_name or "")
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


# ---------------- ZERO-HARDCODING UNIVERSAL DISH MATCHING ----------------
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
    raw = re.sub(r"[^a-z0-9\s]", " ", (text or "").lower()).split()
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
    return bool(MULTIPACK_RE.search(dish_name or ""))


def _violates_veg_preference(dish_name: str, user_query: str) -> bool:
    q_tokens = set(_meaningful_tokens(user_query))
    d_tokens = set(_meaningful_tokens(dish_name))
    return bool(not (q_tokens & NON_VEG_WORDS) and (d_tokens & NON_VEG_WORDS))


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
        elif total >= 2 and matched >= max(1, total - 1) and cov >= 0.55 and not is_combo:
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
    q_clean = re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).strip()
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


def _resolve_initial_zomato_city_slug(location: str, live_cities: list = None, lat=None, lng=None) -> str:
    if live_cities:
        first_c = _sanitize_city_slug(live_cities[0])
        if first_c:
            if first_c in ("bengaluru", "bangalore"):
                return "bangalore"
            if first_c in ("delhi", "new-delhi", "noida", "gurgaon", "gurugram", "faridabad", "ghaziabad"):
                return "ncr"
            return first_c

    if lat is not None and lng is not None:
        if 18.85 <= lat <= 19.86 and 72.65 <= lng <= 73.30:
            return "mumbai"
        if 28.35 <= lat <= 28.90 and 76.80 <= lng <= 77.60:
            return "ncr"

    low = (location or "").lower().strip()
    if low in ("bengaluru", "bangalore"):
        return "bangalore"
    if low in ("delhi", "new delhi", "noida", "gurgaon", "gurugram", "faridabad", "ghaziabad"):
        return "ncr"
    return _sanitize_city_slug(low)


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
    cleaned = re.sub(r"\b\d{6}\b", "", (text or "").lower())
    cleaned = re.sub(r"[^a-z0-9\s-]", " ", cleaned)
    words = [w for w in cleaned.split() if w]
    if not words:
        return []

    if any(w in ("road", "marg", "lane", "street", "station", "railway", "college", "school", "university", "hospital", "mall") for w in words):
        return []

    out = []

    def push(s: str):
        s = re.sub(r"-+", "-", (s or "").strip("-"))
        if s and len(s) >= 3 and s not in NON_AREA_TOKENS and s not in out:
            out.append(s)

    if len(words) == 2 and words[1] in JOINABLE_SUFFIXES:
        push("".join(words))

    full_slug = "-".join(words)
    if len(words) == 2 and words[0] not in NON_AREA_TOKENS and words[1] not in NON_AREA_TOKENS and len(words[0]) >= 4 and len(words[1]) >= 4:
        push(words[0])
        push(words[1])
        push(full_slug)
    else:
        push(full_slug)
        base_no_dir = " ".join(w for w in words if w not in ("east", "west", "north", "south"))
        if base_no_dir and base_no_dir != " ".join(words):
            push(base_no_dir.replace(" ", "-"))

    return _expand_town_spellings(out)


# ---------------- 1. SWIGGY ALL-INDIA LIVE ENGINE ----------------
def is_swiggy_unserviceable(data: dict) -> bool:
    if not isinstance(data, dict):
        return True
    raw_dump = json.dumps(data).lower()
    return any(k in raw_dump for k in ("location_unserviceable", "swiggy_not_present", "not present at this location"))


def build_swiggy_direct_url(rest_info: dict, dish_name: str, raw_city_slug: str) -> str:
    rest_id = str(rest_info.get("id", "")).strip()
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    rest_slug = slugs.get("restaurant") or rest_info.get("slugString") or ""
    city_s = slugs.get("city") or raw_city_slug

    clean_dish = clean_highlight_phrase(dish_name) or dish_name
    q = urllib.parse.quote_plus(clean_dish)
    if rest_id and rest_slug:
        if f"rest{rest_id}" not in rest_slug:
            rest_slug = f"{rest_slug}-rest{rest_id}"
        base_url = f"https://www.swiggy.com/city/{city_s}/{rest_slug}?query={q}"
        return append_text_highlight(base_url, dish_name)

    rest_name = rest_info.get("name", "")
    fallback_q = urllib.parse.quote_plus(f"{rest_name} {clean_dish}".strip())
    fallback = f"https://www.swiggy.com/search?query={fallback_q}"
    return append_text_highlight(fallback, dish_name)


def _swiggy_rest_distance(rest_info: dict, user_lat=None, user_lng=None) -> float:
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    travel_km = sla.get("lastMileTravel")
    dist_km = float(travel_km) if isinstance(travel_km, (int, float)) and travel_km > 0 else 99.0

    lat_long = rest_info.get("latLong") or ""
    if user_lat and user_lng and "," in str(lat_long):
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
    if dist_km > MAX_DELIVERY_KM and dist_km != 99.0:
        return False
    if not _swiggy_is_open(rest_info):
        return True
    if rest_info.get("unserviceable") is True:
        return False
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    serviceability = str(sla.get("serviceability") or "").upper()
    if serviceability and serviceability not in ("SERVICEABLE", "CLOSED"):
        return False
    return True


def _record_swiggy_city(rest_info: dict, city_counter: Counter, brand: str = ""):
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    c_slug = _sanitize_city_slug(slugs.get("city") or "", brand)
    if c_slug and len(c_slug) >= 3:
        city_counter[c_slug] += 1


def _resolve_display_locality(rest_info: dict, user_location: str = "", user_area: str = "") -> str:
    area_name = clean_name(rest_info.get("areaName") or "")
    loc_name = clean_name(rest_info.get("locality") or "")
    raw_loc = area_name or loc_name
    if not raw_loc:
        return clean_name(user_location)

    loc_low = raw_loc.lower()
    if user_location and loc_low not in user_area.lower() and loc_low != user_location.lower():
        for seg in (user_area or "").split(","):
            seg_c = clean_name(seg)
            if seg_c and not any(w in seg_c.lower() for w in ("road", "school", "college", "station", "marg")):
                return seg_c
        return clean_name(user_location)
    return raw_loc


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
            if not (info.get("price") or info.get("defaultPrice")) and (info.get("cuisines") or info.get("avgRating")):
                current_rest = info
            elif info.get("price") or info.get("defaultPrice"):
                raw_price = info.get("price") or info.get("defaultPrice") or 0
                price = round(raw_price / 100, 2)
                if price > 0:
                    rest_info = current_rest or {}
                    dist_km = _swiggy_rest_distance(rest_info, user_lat, user_lng)
                    if not _is_swiggy_rest_in_range(rest_info, dist_km):
                        return

                    is_open = _swiggy_is_open(rest_info)
                    _record_swiggy_city(rest_info, city_counter, brand)
                    locality = _resolve_display_locality(rest_info, user_location, user_area)
                    if locality and len(locality) >= 3:
                        area_counter[locality] += 1

                    dish_clean = clean_name(info.get("name"))
                    rest_name = clean_name(rest_info.get("name", "Swiggy Restaurant"))
                    display_rest = format_rest_with_locality(rest_name, locality)

                    candidates.append({
                        "dish_name": dish_clean,
                        "restaurant": display_rest,
                        "raw_restaurant": rest_name,
                        "locality": locality,
                        "base_price": price,
                        "distance_km": dist_km,
                        "is_open": is_open,
                        "url": build_swiggy_direct_url(rest_info, dish_clean, raw_city_slug),
                    })
                    return

        for v in obj.values():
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
                    area_name = clean_name(info.get("areaName") or "")
                    if area_name and len(area_name) >= 3:
                        area_counter[area_name] += 1
                    out_list.append({
                        "id": rid,
                        "info": info,
                        "distance_km": dist_km,
                        "is_open": _swiggy_is_open(info),
                    })
        for v in obj.values():
            extract_swiggy_restaurants(v, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_restaurants(item, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)


def extract_swiggy_menu_dishes(obj, dishes: list, seen: set):
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("name") and (info.get("price") or info.get("defaultPrice")):
            if info.get("inStock") == 0:
                return
            raw_price = info.get("price") or info.get("defaultPrice") or 0
            price = round(raw_price / 100, 2)
            name = clean_name(info.get("name"))
            if 15 <= price <= 3000 and len(name) >= 3 and name.lower() not in seen:
                seen.add(name.lower())
                dishes.append({"name": name, "price": price})
                return
        for v in obj.values():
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
            if brands_are_same(c.get("raw_restaurant", c["restaurant"]), brand)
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
            "dish_name": item["dish_name"],
            "base_price": item["base_price"],
            "delivery_fee": 35,
            "packaging_fee": 20,
            "platform_fee": 10,
            "discount": 0,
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
            with opener.open(req, timeout=8) as resp:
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
            has_target_brand = any(brands_are_same(it["restaurant"], brand) for it in results)

        if not has_target_brand:
            data_r = call_search(brand, tab="RESTAURANT")
            if data_r and not is_swiggy_unserviceable(data_r):
                rests = []
                extract_swiggy_restaurants(data_r, rests, set(), area_counter, city_counter, lat, lng, brand)
                matching_rests = [r for r in rests if brands_are_same(r["info"].get("name", ""), brand)]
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
                        r_name = clean_name(r_info.get("name", format_brand_display(brand)))
                        disp_rest = format_rest_with_locality(r_name, locality)
                        batch = []
                        for best in matches[:5]:
                            batch.append({
                                "app": "Swiggy",
                                "query_dish": dish,
                                "restaurant": disp_rest,
                                "locality": locality,
                                "dish_name": best["name"],
                                "base_price": best["price"],
                                "delivery_fee": 35,
                                "packaging_fee": 20,
                                "platform_fee": 10,
                                "discount": 0,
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

    top_areas = [name for name, _ in area_counter.most_common(6)]
    top_cities = _expand_town_spellings([c for c, _ in city_counter.most_common(3)])
    return results, top_areas, top_cities


# ---------------- 2. ZOMATO ALL-INDIA DYNAMIC ENGINE + CLOUD IP BYPASS ----------------
def _get_working_zomato_proxy() -> str:
    env_proxy = os.getenv("ZOMATO_PROXY_URL", "").strip()
    if env_proxy:
        return env_proxy

    now = time.time()
    if _CACHED_ZOMATO_PROXY["url"] and (now - _CACHED_ZOMATO_PROXY["ts"] < 900):
        return _CACHED_ZOMATO_PROXY["url"]

    candidates = []
    proxy_sources = [
        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=3000&country=IN,SG,AE,GB&ssl=yes&anonymity=elite,anonymous",
        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=2500&country=all&ssl=yes&anonymity=elite",
    ]
    for src in proxy_sources:
        try:
            req = urllib.request.Request(src, headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=4) as resp:
                lines = resp.read().decode("utf-8", errors="ignore").splitlines()
                for ln in lines:
                    p = ln.strip()
                    if re.match(r"^\d+\.\d+\.\d+\.\d+:\d+$", p):
                        full_p = f"http://{p}"
                        if full_p not in candidates:
                            candidates.append(full_p)
            if len(candidates) >= 24:
                break
        except Exception as e:
            print(f"Proxy list fetch warning: {e}")

    print(f"Zomato proxy candidates fetched: {len(candidates)}")
    if not candidates:
        return ""

    def test_proxy(p_url: str) -> str:
        try:
            r = curl_requests.get(
                "https://www.zomato.com/webroutes/location/search?q=mumbai",
                impersonate="chrome",
                headers={"Accept": "application/json, text/plain, */*", "Referer": "https://www.zomato.com/"},
                proxies={"http": p_url, "https": p_url},
                timeout=3.8,
            )
            if r.status_code == 200 and "locationSuggestions" in (r.text or ""):
                return p_url
        except Exception:
            pass
        return ""

    with ThreadPoolExecutor(max_workers=16) as pool:
        for res in pool.map(test_proxy, candidates[:24]):
            if res:
                _CACHED_ZOMATO_PROXY["url"] = res
                _CACHED_ZOMATO_PROXY["ts"] = time.time()
                return res
    return ""


def _build_dynamic_locality_slugs(target_areas: list, live_areas: list, live_cities: list, area: str, location: str = "", city_slug: str = "") -> list:
    raw_slugs = []

    def push_raw(s: str):
        s = re.sub(r"-+", "-", (s or "").lower().strip("-"))
        if s and len(s) >= 3 and s not in raw_slugs:
            raw_slugs.append(s)

    def push_many(text: str):
        for s in _expand_area_text_to_slugs(text):
            if s not in raw_slugs:
                raw_slugs.append(s)

    for ta in (target_areas or []):
        push_many(ta)

    for seg in (area or "").split(","):
        push_many(seg)

    for la in (live_areas or []):
        push_many(la)

    if location:
        push_many(location)
        for loc_s in _expand_town_spellings([_sanitize_city_slug(location)]):
            push_raw(loc_s)
            push_raw(f"{loc_s}-locality")

    for lc in (live_cities or []):
        push_raw(lc)
        push_raw(f"{lc}-locality")

    city_suffixes = []
    if location:
        loc_c = _sanitize_city_slug(location)
        if loc_c:
            city_suffixes.append(loc_c)
    if city_slug and city_slug not in city_suffixes:
        city_suffixes.append(city_slug)

    final_slugs = []
    for s in raw_slugs:
        if s not in final_slugs:
            final_slugs.append(s)
        if not s.endswith("-locality"):
            for cs in city_suffixes:
                if s != cs and not s.endswith(f"-{cs}"):
                    suff = f"{s}-{cs}"
                    if suff not in final_slugs:
                        final_slugs.append(suff)

    return final_slugs[:16]


def _brand_slug_variants(brand: str) -> list:
    clean_b = re.sub(r"\(.*?\)|\[.*?\]", " ", brand or "")
    clean_b = re.split(r"\s+-\s+", clean_b)[0]
    raw = re.sub(r"['’`]", "", clean_b.lower())
    raw = re.sub(r"[^a-z0-9\s]", " ", raw).strip()
    s1 = re.sub(r"\s+", "-", raw)

    if "domino" in s1:
        return ["dominos-pizza"]
    if "mcdonald" in s1 or s1 == "mcd":
        return ["mcdonalds"]
    if "burger-king" in s1 or s1 == "bk":
        return ["burger-king"]
    if "pizza-hut" in s1:
        return ["pizza-hut"]
    if "wow-momo" in s1:
        return ["wow-momo"]
    if "la-pinoz" in s1:
        return ["la-pinoz-pizza"]
    if s1 == "kfc":
        return ["kfc"]

    variants = [s1] if s1 else []
    no_suffix = re.sub(r"-(pizza|pizzas|burgers|burger|biryani|coffee|bakery|restaurant|restaurants|cafe|bar|kitchen)$", "", s1)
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
            lat_v = contact.get("latitude") or contact.get("lat")
            lng_v = contact.get("longitude") or contact.get("lng") or contact.get("lon")
            if lat_v and lng_v:
                meta["lat"] = float(lat_v)
                meta["lng"] = float(lng_v)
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
                    if 25 <= price <= 2500:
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
            if 25 <= price <= 2500:
                cleaned = clean_name(name)
                if len(cleaned) >= 3 and cleaned.lower() not in seen:
                    seen.add(cleaned.lower())
                    dishes.append({"name": cleaned, "price": price})
                    return
        for v in obj.values():
            _walk_zomato_json(v, dishes, seen)
    elif isinstance(obj, list):
        for it in obj:
            _walk_zomato_json(it, dishes, seen)


def _collect_zomato_outlets_from_json(obj, out_list: list, seen_urls: set, from_local_page: bool = False):
    if isinstance(obj, dict):
        res_url = (
            obj.get("orderUrl") or obj.get("resUrl") or obj.get("clickUrl")
            or obj.get("pageUrl") or obj.get("url") or ""
        )
        if isinstance(res_url, str):
            m = re.match(
                r"^(?:https?://www\.zomato\.com)?/([a-z0-9-]+)/([a-z0-9-]+)(?:/(?:order|info|menu|book|reviews))?/?(?:\?.*)?$",
                res_url.strip(),
                flags=re.I,
            )
            if m:
                c_part, r_part = m.group(1).lower(), m.group(2).lower()
                bad_city = {"webroutes", "php", "mobile", "partner", "blog", "who-we-are", "contact", "policies"}
                bad_rest = {"delivery", "restaurants", "dine-out", "nightlife", "collection", "collections", "order-food-online"}
                if c_part not in bad_city and r_part not in bad_rest and not r_part.endswith("-restaurants"):
                    clean = f"https://www.zomato.com/{c_part}/{r_part}/order"
                    if clean not in seen_urls:
                        seen_urls.add(clean)
                        lat_v = obj.get("latitude") or obj.get("lat")
                        lng_v = obj.get("longitude") or obj.get("lng") or obj.get("lon")
                        try:
                            lat_f = float(lat_v) if lat_v else None
                            lng_f = float(lng_v) if lng_v else None
                        except Exception:
                            lat_f, lng_f = None, None
                        out_list.append({
                            "url": clean,
                            "name": clean_name(obj.get("name") or obj.get("title") or ""),
                            "lat": lat_f,
                            "lng": lng_f,
                            "from_local": from_local_page,
                        })
        for v in obj.values():
            _collect_zomato_outlets_from_json(v, out_list, seen_urls, from_local_page)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_outlets_from_json(it, out_list, seen_urls, from_local_page)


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
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            return dishes, meta
        except Exception:
            pass

    m_state = re.search(r"window\.__PRELOADED_STATE__\s*=\s*JSON\.parse\(\"(.+?)\"\);", text)
    if m_state:
        try:
            unescaped = bytes(m_state.group(1), "utf-8").decode("unicode_escape")
            parsed = json.loads(unescaped)
            meta = _extract_zomato_rest_meta(parsed)
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            if dishes:
                return dishes, meta
        except Exception:
            pass

    for m in re.finditer(r"<h3[^>]*>(.*?)</h3>(.{0,650})", text, flags=re.S | re.I):
        raw_name = re.sub(r"<[^>]+>", " ", m.group(1))
        name = clean_name(raw_name)
        if not name or len(name) < 3 or len(name) > 90 or name.lower() in seen:
            continue
        snippet = re.sub(r"<[^>]+>", " ", m.group(2))
        pm = re.search(r"(?:₹|Rs\.?)\s*(\d+(?:\.\d+)?)(?!\s*(?:off|cashback|save|discount))", snippet, flags=re.I)
        if pm:
            price = float(pm.group(1))
            ifMil gaya exact scene bro! 👀

Tere GitHub pe jo `scraper.py` hai wo **2 din purana commit ([3e9bbea](https://github.com/nixay09-blip/food-price-compare/commit/3e9bbea43f8037378c43aabb2089b7e76fff76cb))** hai — ismein humara proxy bypass aur `Zomato direct attempt` wala debug log **save hi nahi hua hai**. Isliye Render [Logs](https://dashboard.render.com/web/srv-dcf7uivb9u1s738misjg/logs) mein Zomato ka status/error chhup raha tha aur sirf `Zomato=0` aa raha tha!

---

### Is Naye `scraper.py` Mein Kya Fix Kiya Hai 🛠️
1. **Debug Logs + Fast-Fail:** Ab [Logs](https://dashboard.render.com/web/srv-dcf7uivb9u1s738misjg/logs) mein exact status dikhega (`Zomato direct attempt: status=403/200`). Agar Render IP pe `403` mile toh 10 sec waste karne ki jagah turant proxy try karega ⚡
2. **Auto Proxy Bypass + Env Support:** Working proxy (`IN/SG/AE/GB` ya `all`) auto-detect karke Zomato fetch karega *(aur agar future mein Render env mein `ZOMATO_PROXY_URL` daale toh usko bhi directly use kar lega)* 🌐
3. **Zero Syntax Errors:** Pichle wale `if dist_km != ...` typo ko clean kar diya hai — Swiggy engine bilkul same aur safe rakha hai ✅

---

### GitHub pe `scraper.py` Replace Kar De 📋
`scraper.py` khol → **Edit (pencil icon)** → **`Ctrl + A` → `Backspace`** → ye pura code paste karke commit kar de 👇

```python
import asyncio
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from difflib import SequenceMatcher
import gzip
import http.cookiejar
import json
import math
import os
import random
import re
import time
import urllib.parse
import urllib.request
from curl_cffi import requests as curl_requests

from matcher import brands_are_same, canonical_brand_key, strip_locality_tag, AMBIGUOUS_BRAND_WORDS

MAX_DELIVERY_KM = 8.0

ZOMATO_CITY_IDS = {
    "ncr": 1, "delhi": 1, "kolkata": 2, "mumbai": 3, "bangalore": 4,
    "bengaluru": 4, "pune": 5, "hyderabad": 6, "chennai": 7, "lucknow": 8,
    "kochi": 9, "jaipur": 10, "ahmedabad": 11, "chandigarh": 12, "goa": 13,
    "indore": 14, "nashik": 16, "ludhiana": 20, "guwahati": 21, "amritsar": 22,
    "kanpur": 23, "prayagraj": 24, "aurangabad": 25, "bhopal": 26, "ranchi": 27,
    "visakhapatnam": 28, "bhubaneswar": 29, "coimbatore": 30, "mangalore": 31,
    "vadodara": 32, "nagpur": 33, "agra": 34, "dehradun": 35, "mysore": 36,
    "puducherry": 37, "surat": 38, "varanasi": 39, "patna": 40,
}

TOWN_SPELLING_ALIASES = {
    "umargam": ["umbergaon", "umergaon"],
    "umbergaon": ["umargam", "umergaon"],
    "umergaon": ["umargam", "umbergaon"],
    "bengaluru": ["bangalore"],
    "bangalore": ["bengaluru"],
    "gurugram": ["gurgaon"],
    "gurgaon": ["gurugram"],
    "vadodara": ["baroda"],
    "baroda": ["vadodara"],
    "mysuru": ["mysore"],
    "mysore": ["mysuru"],
    "mangaluru": ["mangalore"],
    "mangalore": ["mangaluru"],
    "belagavi": ["belgaum"],
    "belgaum": ["belagavi"],
    "kochi": ["cochin"],
    "puducherry": ["pondicherry"],
}

STOPWORDS = {"and", "the", "for", "with", "of", "in", "on", "to", "a", "an", "by"}
NON_VEG_WORDS = {"chicken", "mutton", "egg", "fish", "prawn", "meat", "keema", "pepperoni", "sausage", "bacon", "ham", "nonveg"}

MULTIPACK_RE = re.compile(
    r"(?:^\s*\d+\s+[a-z]|\b\d+\s*(?:x|pcs?|pieces?|pack|packs|set|nos?)\b|\b(?:pack|set|buy|get)\s+\d+|\+|&|\b(?:combo|meal|feast|bucket|platter|hamper|party|duo|trio|doubles|box\s+of)\b)",
    flags=re.I,
)

NON_AREA_TOKENS = {
    "east", "west", "north", "south", "road", "marg", "lane", "street", "nagar",
    "colony", "sector", "phase", "block", "area", "mall", "plaza", "tower",
    "opp", "near", "main", "new", "old", "upper", "lower", "central", "city",
    "town", "locality", "station", "railway", "chowk", "circle", "cross", "gate",
    "college", "university", "hospital", "garden", "park", "complex", "building",
    "chawl", "society", "residency", "heights", "hights", "square", "center",
    "centre", "vihar", "pada", "hill", "corner", "drive", "point", "india",
    "maharashtra", "gujarat", "karnataka", "delhi", "tamil", "nadu",
    "telangana", "bengal", "pradesh", "rajasthan", "kerala", "punjab", "haryana",
}

JOINABLE_SUFFIXES = {"gate", "baug", "bagh", "wadi", "puri", "nagar", "ganj", "chowk", "bazar", "bazaar"}

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

_CACHED_ZOMATO_PROXY = {"url": "", "ts": 0.0}


def _haversine_km(lat1, lng1, lat2, lng2) -> float:
    r = 6371.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def clean_name(text: str) -> str:
    text = re.sub(r"\s+", " ", text or "").strip()
    return text.rstrip(".,- ")


def _sanitize_city_slug(raw_slug: str, brand: str = "") -> str:
    s = re.sub(r"[^a-z0-9-]+", "-", (raw_slug or "").lower().strip()).strip("-")
    if not s:
        return ""
    s = re.sub(
        r"-(dominos|domino|kfc|mcdonalds|mcd|burger-king|pizza-hut|subway|la-pinoz|wow-momo|behrouz|starbucks|delivery|store|outlet)$",
        "",
        s,
    ).strip("-")
    if brand:
        b_tok = re.sub(r"[^a-z0-9]+", "-", brand.lower().strip()).strip("-").split("-")[0]
        if len(b_tok) >= 4 and s.endswith("-" + b_tok):
            s = s[: -(len(b_tok) + 1)].strip("-")
    return s


def _expand_town_spellings(slug_list: list) -> list:
    out = []
    for s in slug_list:
        clean = re.sub(r"[^a-z0-9-]+", "-", (s or "").lower().strip()).strip("-")
        if not clean:
            continue
        if clean not in out:
            out.append(clean)
        for alias in TOWN_SPELLING_ALIASES.get(clean, []):
            if alias not in out:
                out.append(alias)
    return out


def format_rest_with_locality(rest_name: str, locality: str) -> str:
    r = clean_name(rest_name)
    loc = clean_name(locality)
    if not loc or "(" in r or loc.lower() in r.lower():
        return r
    return f"{r} ({loc})"


def format_brand_display(brand: str) -> str:
    words = (brand or "").strip().split()
    out = []
    for w in words:
        if any(c.isupper() for c in w):
            out.append(w)
        else:
            out.append(w[0].upper() + w[1:] if w else "")
    return " ".join(out)


def clean_highlight_phrase(dish_name: str) -> str:
    t = re.sub(r"\[.*?\]|\(.*?\)", "", dish_name or "")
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


# ---------------- ZERO-HARDCODING UNIVERSAL DISH MATCHING ----------------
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
    raw = re.sub(r"[^a-z0-9\s]", " ", (text or "").lower()).split()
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
    return bool(MULTIPACK_RE.search(dish_name or ""))


def _violates_veg_preference(dish_name: str, user_query: str) -> bool:
    q_tokens = set(_meaningful_tokens(user_query))
    d_tokens = set(_meaningful_tokens(dish_name))
    return bool(not (q_tokens & NON_VEG_WORDS) and (d_tokens & NON_VEG_WORDS))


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
        elif total >= 2 and matched >= max(1, total - 1) and cov >= 0.55 and not is_combo:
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
    q_clean = re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).strip()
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


def _resolve_initial_zomato_city_slug(location: str, live_cities: list = None, lat=None, lng=None) -> str:
    if live_cities:
        first_c = _sanitize_city_slug(live_cities[0])
        if first_c:
            if first_c in ("bengaluru", "bangalore"):
                return "bangalore"
            if first_c in ("delhi", "new-delhi", "noida", "gurgaon", "gurugram", "faridabad", "ghaziabad"):
                return "ncr"
            return first_c

    if lat is not None and lng is not None:
        if 18.85 <= lat <= 19.86 and 72.65 <= lng <= 73.30:
            return "mumbai"
        if 28.35 <= lat <= 28.90 and 76.80 <= lng <= 77.60:
            return "ncr"

    low = (location or "").lower().strip()
    if low in ("bengaluru", "bangalore"):
        return "bangalore"
    if low in ("delhi", "new delhi", "noida", "gurgaon", "gurugram", "faridabad", "ghaziabad"):
        return "ncr"
    return _sanitize_city_slug(low)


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
    cleaned = re.sub(r"\b\d{6}\b", "", (text or "").lower())
    cleaned = re.sub(r"[^a-z0-9\s-]", " ", cleaned)
    words = [w for w in cleaned.split() if w]
    if not words:
        return []

    if any(w in ("road", "marg", "lane", "street", "station", "railway", "college", "school", "university", "hospital", "mall") for w in words):
        return []

    out = []

    def push(s: str):
        s = re.sub(r"-+", "-", (s or "").strip("-"))
        if s and len(s) >= 3 and s not in NON_AREA_TOKENS and s not in out:
            out.append(s)

    if len(words) == 2 and words[1] in JOINABLE_SUFFIXES:
        push("".join(words))

    full_slug = "-".join(words)
    if len(words) == 2 and words[0] not in NON_AREA_TOKENS and words[1] not in NON_AREA_TOKENS and len(words[0]) >= 4 and len(words[1]) >= 4:
        push(words[0])
        push(words[1])
        push(full_slug)
    else:
        push(full_slug)
        base_no_dir = " ".join(w for w in words if w not in ("east", "west", "north", "south"))
        if base_no_dir and base_no_dir != " ".join(words):
            push(base_no_dir.replace(" ", "-"))

    return _expand_town_spellings(out)


# ---------------- 1. SWIGGY ALL-INDIA LIVE ENGINE ----------------
def is_swiggy_unserviceable(data: dict) -> bool:
    if not isinstance(data, dict):
        return True
    raw_dump = json.dumps(data).lower()
    return any(k in raw_dump for k in ("location_unserviceable", "swiggy_not_present", "not present at this location"))


def build_swiggy_direct_url(rest_info: dict, dish_name: str, raw_city_slug: str) -> str:
    rest_id = str(rest_info.get("id", "")).strip()
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    rest_slug = slugs.get("restaurant") or rest_info.get("slugString") or ""
    city_s = slugs.get("city") or raw_city_slug

    clean_dish = clean_highlight_phrase(dish_name) or dish_name
    q = urllib.parse.quote_plus(clean_dish)
    if rest_id and rest_slug:
        if f"rest{rest_id}" not in rest_slug:
            rest_slug = f"{rest_slug}-rest{rest_id}"
        base_url = f"https://www.swiggy.com/city/{city_s}/{rest_slug}?query={q}"
        return append_text_highlight(base_url, dish_name)

    rest_name = rest_info.get("name", "")
    fallback_q = urllib.parse.quote_plus(f"{rest_name} {clean_dish}".strip())
    fallback = f"https://www.swiggy.com/search?query={fallback_q}"
    return append_text_highlight(fallback, dish_name)


def _swiggy_rest_distance(rest_info: dict, user_lat=None, user_lng=None) -> float:
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    travel_km = sla.get("lastMileTravel")
    dist_km = float(travel_km) if isinstance(travel_km, (int, float)) and travel_km > 0 else 99.0

    lat_long = rest_info.get("latLong") or ""
    if user_lat and user_lng and "," in str(lat_long):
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
    if dist_km > MAX_DELIVERY_KM and dist_km != 99.0:
        return False
    if not _swiggy_is_open(rest_info):
        return True
    if rest_info.get("unserviceable") is True:
        return False
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    serviceability = str(sla.get("serviceability") or "").upper()
    if serviceability and serviceability not in ("SERVICEABLE", "CLOSED"):
        return False
    return True


def _record_swiggy_city(rest_info: dict, city_counter: Counter, brand: str = ""):
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    c_slug = _sanitize_city_slug(slugs.get("city") or "", brand)
    if c_slug and len(c_slug) >= 3:
        city_counter[c_slug] += 1


def _resolve_display_locality(rest_info: dict, user_location: str = "", user_area: str = "") -> str:
    area_name = clean_name(rest_info.get("areaName") or "")
    loc_name = clean_name(rest_info.get("locality") or "")
    raw_loc = area_name or loc_name
    if not raw_loc:
        return clean_name(user_location)

    loc_low = raw_loc.lower()
    if user_location and loc_low not in user_area.lower() and loc_low != user_location.lower():
        for seg in (user_area or "").split(","):
            seg_c = clean_name(seg)
            if seg_c and not any(w in seg_c.lower() for w in ("road", "school", "college", "station", "marg")):
                return seg_c
        return clean_name(user_location)
    return raw_loc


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
            if not (info.get("price") or info.get("defaultPrice")) and (info.get("cuisines") or info.get("avgRating")):
                current_rest = info
            elif info.get("price") or info.get("defaultPrice"):
                raw_price = info.get("price") or info.get("defaultPrice") or 0
                price = round(raw_price / 100, 2)
                if price > 0:
                    rest_info = current_rest or {}
                    dist_km = _swiggy_rest_distance(rest_info, user_lat, user_lng)
                    if not _is_swiggy_rest_in_range(rest_info, dist_km):
                        return

                    is_open = _swiggy_is_open(rest_info)
                    _record_swiggy_city(rest_info, city_counter, brand)
                    locality = _resolve_display_locality(rest_info, user_location, user_area)
                    if locality and len(locality) >= 3:
                        area_counter[locality] += 1

                    dish_clean = clean_name(info.get("name"))
                    rest_name = clean_name(rest_info.get("name", "Swiggy Restaurant"))
                    display_rest = format_rest_with_locality(rest_name, locality)

                    candidates.append({
                        "dish_name": dish_clean,
                        "restaurant": display_rest,
                        "raw_restaurant": rest_name,
                        "locality": locality,
                        "base_price": price,
                        "distance_km": dist_km,
                        "is_open": is_open,
                        "url": build_swiggy_direct_url(rest_info, dish_clean, raw_city_slug),
                    })
                    return

        for v in obj.values():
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
                    area_name = clean_name(info.get("areaName") or "")
                    if area_name and len(area_name) >= 3:
                        area_counter[area_name] += 1
                    out_list.append({
                        "id": rid,
                        "info": info,
                        "distance_km": dist_km,
                        "is_open": _swiggy_is_open(info),
                    })
        for v in obj.values():
            extract_swiggy_restaurants(v, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_restaurants(item, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng, brand)


def extract_swiggy_menu_dishes(obj, dishes: list, seen: set):
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("name") and (info.get("price") or info.get("defaultPrice")):
            if info.get("inStock") == 0:
                return
            raw_price = info.get("price") or info.get("defaultPrice") or 0
            price = round(raw_price / 100, 2)
            name = clean_name(info.get("name"))
            if 15 <= price <= 3000 and len(name) >= 3 and name.lower() not in seen:
                seen.add(name.lower())
                dishes.append({"name": name, "price": price})
                return
        for v in obj.values():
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
            if brands_are_same(c.get("raw_restaurant", c["restaurant"]), brand)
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
            "dish_name": item["dish_name"],
            "base_price": item["base_price"],
            "delivery_fee": 35,
            "packaging_fee": 20,
            "platform_fee": 10,
            "discount": 0,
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
            with opener.open(req, timeout=8) as resp:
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
            has_target_brand = any(brands_are_same(it["restaurant"], brand) for it in results)

        if not has_target_brand:
            data_r = call_search(brand, tab="RESTAURANT")
            if data_r and not is_swiggy_unserviceable(data_r):
                rests = []
                extract_swiggy_restaurants(data_r, rests, set(), area_counter, city_counter, lat, lng, brand)
                matching_rests = [r for r in rests if brands_are_same(r["info"].get("name", ""), brand)]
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
                        r_name = clean_name(r_info.get("name", format_brand_display(brand)))
                        disp_rest = format_rest_with_locality(r_name, locality)
                        batch = []
                        for best in matches[:5]:
                            batch.append({
                                "app": "Swiggy",
                                "query_dish": dish,
                                "restaurant": disp_rest,
                                "locality": locality,
                                "dish_name": best["name"],
                                "base_price": best["price"],
                                "delivery_fee": 35,
                                "packaging_fee": 20,
                                "platform_fee": 10,
                                "discount": 0,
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

    top_areas = [name for name, _ in area_counter.most_common(6)]
    top_cities = _expand_town_spellings([c for c, _ in city_counter.most_common(3)])
    return results, top_areas, top_cities


# ---------------- 2. ZOMATO ALL-INDIA DYNAMIC ENGINE + CLOUD IP BYPASS ----------------
def _get_working_zomato_proxy() -> str:
    env_proxy = os.getenv("ZOMATO_PROXY_URL", "").strip()
    if env_proxy:
        return env_proxy

    now = time.time()
    if _CACHED_ZOMATO_PROXY["url"] and (now - _CACHED_ZOMATO_PROXY["ts"] < 900):
        return _CACHED_ZOMATO_PROXY["url"]

    candidates = []
    proxy_sources = [
        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=3000&country=IN,SG,AE,GB&ssl=yes&anonymity=elite,anonymous",
        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=2500&country=all&ssl=yes&anonymity=elite",
    ]
    for src in proxy_sources:
        try:
            req = urllib.request.Request(src, headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=4) as resp:
                lines = resp.read().decode("utf-8", errors="ignore").splitlines()
                for ln in lines:
                    p = ln.strip()
                    if re.match(r"^\d+\.\d+\.\d+\.\d+:\d+$", p):
                        full_p = f"http://{p}"
                        if full_p not in candidates:
                            candidates.append(full_p)
            if len(candidates) >= 24:
                break
        except Exception as e:
            print(f"Proxy list fetch warning: {e}")

    print(f"Zomato proxy candidates fetched: {len(candidates)}")
    if not candidates:
        return ""

    def test_proxy(p_url: str) -> str:
        try:
            r = curl_requests.get(
                "https://www.zomato.com/webroutes/location/search?q=mumbai",
                impersonate="chrome",
                headers={"Accept": "application/json, text/plain, */*", "Referer": "https://www.zomato.com/"},
                proxies={"http": p_url, "https": p_url},
                timeout=3.8,
            )
            if r.status_code == 200 and "locationSuggestions" in (r.text or ""):
                return p_url
        except Exception:
            pass
        return ""

    with ThreadPoolExecutor(max_workers=16) as pool:
        for res in pool.map(test_proxy, candidates[:24]):
            if res:
                _CACHED_ZOMATO_PROXY["url"] = res
                _CACHED_ZOMATO_PROXY["ts"] = time.time()
                return res
    return ""


def _build_dynamic_locality_slugs(target_areas: list, live_areas: list, live_cities: list, area: str, location: str = "", city_slug: str = "") -> list:
    raw_slugs = []

    def push_raw(s: str):
        s = re.sub(r"-+", "-", (s or "").lower().strip("-"))
        if s and len(s) >= 3 and s not in raw_slugs:
            raw_slugs.append(s)

    def push_many(text: str):
        for s in _expand_area_text_to_slugs(text):
            if s not in raw_slugs:
                raw_slugs.append(s)

    for ta in (target_areas or []):
        push_many(ta)

    for seg in (area or "").split(","):
        push_many(seg)

    for la in (live_areas or []):
        push_many(la)

    if location:
        push_many(location)
        for loc_s in _expand_town_spellings([_sanitize_city_slug(location)]):
            push_raw(loc_s)
            push_raw(f"{loc_s}-locality")

    for lc in (live_cities or []):
        push_raw(lc)
        push_raw(f"{lc}-locality")

    city_suffixes = []
    if location:
        loc_c = _sanitize_city_slug(location)
        if loc_c:
            city_suffixes.append(loc_c)
    if city_slug and city_slug not in city_suffixes:
        city_suffixes.append(city_slug)

    final_slugs = []
    for s in raw_slugs:
        if s not in final_slugs:
            final_slugs.append(s)
        if not s.endswith("-locality"):
            for cs in city_suffixes:
                if s != cs and not s.endswith(f"-{cs}"):
                    suff = f"{s}-{cs}"
                    if suff not in final_slugs:
                        final_slugs.append(suff)

    return final_slugs[:16]


def _brand_slug_variants(brand: str) -> list:
    clean_b = re.sub(r"\(.*?\)|\[.*?\]", " ", brand or "")
    clean_b = re.split(r"\s+-\s+", clean_b)[0]
    raw = re.sub(r"['’`]", "", clean_b.lower())
    raw = re.sub(r"[^a-z0-9\s]", " ", raw).strip()
    s1 = re.sub(r"\s+", "-", raw)

    if "domino" in s1:
        return ["dominos-pizza"]
    if "mcdonald" in s1 or s1 == "mcd":
        return ["mcdonalds"]
    if "burger-king" in s1 or s1 == "bk":
        return ["burger-king"]
    if "pizza-hut" in s1:
        return ["pizza-hut"]
    if "wow-momo" in s1:
        return ["wow-momo"]
    if "la-pinoz" in s1:
        return ["la-pinoz-pizza"]
    if s1 == "kfc":
        return ["kfc"]

    variants = [s1] if s1 else []
    no_suffix = re.sub(r"-(pizza|pizzas|burgers|burger|biryani|coffee|bakery|restaurant|restaurants|cafe|bar|kitchen)$", "", s1)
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
            lat_v = contact.get("latitude") or contact.get("lat")
            lng_v = contact.get("longitude") or contact.get("lng") or contact.get("lon")
            if lat_v and lng_v:
                meta["lat"] = float(lat_v)
                meta["lng"] = float(lng_v)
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
                    if 25 <= price <= 2500:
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
            if 25 <= price <= 2500:
                cleaned = clean_name(name)
                if len(cleaned) >= 3 and cleaned.lower() not in seen:
                    seen.add(cleaned.lower())
                    dishes.append({"name": cleaned, "price": price})
                    return
        for v in obj.values():
            _walk_zomato_json(v, dishes, seen)
    elif isinstance(obj, list):
        for it in obj:
            _walk_zomato_json(it, dishes, seen)


def _collect_zomato_outlets_from_json(obj, out_list: list, seen_urls: set, from_local_page: bool = False):
    if isinstance(obj, dict):
        res_url = (
            obj.get("orderUrl") or obj.get("resUrl") or obj.get("clickUrl")
            or obj.get("pageUrl") or obj.get("url") or ""
        )
        if isinstance(res_url, str):
            m = re.match(
                r"^(?:https?://www\.zomato\.com)?/([a-z0-9-]+)/([a-z0-9-]+)(?:/(?:order|info|menu|book|reviews))?/?(?:\?.*)?$",
                res_url.strip(),
                flags=re.I,
            )
            if m:
                c_part, r_part = m.group(1).lower(), m.group(2).lower()
                bad_city = {"webroutes", "php", "mobile", "partner", "blog", "who-we-are", "contact", "policies"}
                bad_rest = {"delivery", "restaurants", "dine-out", "nightlife", "collection", "collections", "order-food-online"}
                if c_part not in bad_city and r_part not in bad_rest and not r_part.endswith("-restaurants"):
                    clean = f"https://www.zomato.com/{c_part}/{r_part}/order"
                    if clean not in seen_urls:
                        seen_urls.add(clean)
                        lat_v = obj.get("latitude") or obj.get("lat")
                        lng_v = obj.get("longitude") or obj.get("lng") or obj.get("lon")
                        try:
                            lat_f = float(lat_v) if lat_v else None
                            lng_f = float(lng_v) if lng_v else None
                        except Exception:
                            lat_f, lng_f = None, None
                        out_list.append({
                            "url": clean,
                            "name": clean_name(obj.get("name") or obj.get("title") or ""),
                            "lat": lat_f,
                            "lng": lng_f,
                            "from_local": from_local_page,
                        })
        for v in obj.values():
            _collect_zomato_outlets_from_json(v, out_list, seen_urls, from_local_page)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_outlets_from_json(it, out_list, seen_urls, from_local_page)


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
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            return dishes, meta
        except Exception:
            pass

    m_state = re.search(r"window\.__PRELOADED_STATE__\s*=\s*JSON\.parse\(\"(.+?)\"\);", text)
    if m_state:
        try:
            unescaped = bytes(m_state.group(1), "utf-8").decode("unicode_escape")
            parsed = json.loads(unescaped)
            meta = _extract_zomato_rest_meta(parsed)
            _extract_zomato_menulist(parsed, dishes, seen)
            if not dishes:
                _walk_zomato_json(parsed, dishes, seen)
            if dishes:
                return dishes, meta
        except Exception:
            pass

    for m in re.finditer(r"<h3[^>]*>(.*?)</h3>(.{0,650})", text, flags=re.S | re.I):
        raw_name = re.sub(r"<[^>]+>", " ", m.group(1))
        name = clean_name(raw_name)
        if not name or len(name) < 3 or len(name) > 90 or name.lower() in seen:
            continue
        snippet = re.sub(r"<[^>]+>", " ", m.group(2))
        pm = re.search(r"(?:₹|Rs\.?)\s*(\d+(?:\.\d+)?)(?!\s*(?:off|cashback|save|discount))", snippet, flags=re.I)
        if pm:
            price = float(pm.group(1))
            if 25 <= price <= 2500:
                seen.add(name.lower())
                dishes.append({"name": name, "price": price})

    return dishes, meta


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
) -> tuple:
    items = []
    city_slug = _resolve_initial_zomato_city_slug(location, live_cities, lat, lng)
    if not city_slug:
        return items, 0, "no_city_slug"

    locality_slugs = _build_dynamic_locality_slugs(target_areas, live_areas, live_cities, area, location, city_slug)
    session = curl_requests.Session(impersonate="chrome")
    if proxy_url:
        session.proxies = {"http": proxy_url, "https": proxy_url}

    if lat is not None and lng is not None:
        session.cookies.set("lat", str(lat), domain=".zomato.com", path="/")
        session.cookies.set("lon", str(lng), domain=".zomato.com", path="/")
        addr_label = (target_areas[0] if target_areas else (live_areas[0] if live_areas else area)) or location
        zloc_payload = urllib.parse.quote(json.dumps({
            "lat": lat,
            "lon": lng,
            "address": addr_label,
            "city_name": city_slug.title(),
        }))
        session.cookies.set("zlocation", zloc_payload, domain=".zomato.com", path="/")

    html_csrf = ""
    warm_status = 0
    warm_err = ""
    try:
        warm = session.get(f"https://www.zomato.com/{city_slug}/delivery", timeout=6)
        warm_status = warm.status_code
        m_csrf = re.search(r'"csrfToken"\s*:\s*"([^"]+)"', warm.text or "")
        if m_csrf:
            html_csrf = m_csrf.group(1)
    except Exception as e:
        warm_status = -1
        warm_err = str(e)[:120]

    # Fast-fail when datacenter IP is blocked (403/429) so we switch to proxy immediately
    if warm_status in (403, 429) and not proxy_url:
        try:
            probe = curl_requests.get(
                "https://www.zomato.com/webroutes/location/search?q=mumbai",
                headers={"Accept": "application/json, text/plain, */*", "Referer": "https://www.zomato.com/"},
                impersonate="safari15_5",
                timeout=4,
            )
            if probe.status_code != 200 or "locationSuggestions" not in (probe.text or ""):
                return items, warm_status, f"blocked_probe_{probe.status_code}"
        except Exception as e:
            return items, warm_status, f"blocked_probe_err_{str(e)[:80]}"

    def z_get(url: str, is_api: bool = False) -> str:
        csrf_tok = session.cookies.get("csrf") or session.cookies.get("csrftoken") or html_csrf
        headers = {
            "Accept": "application/json, text/plain, */*" if is_api else "text/html,application/xhtml+xml,*/*",
            "Accept-Language": "en-IN,en;q=0.9",
            "Referer": f"https://www.zomato.com/{city_slug}/delivery",
        }
        if is_api:
            headers["x-requested-with"] = "XMLHttpRequest"
            if csrf_tok:
                headers["x-zomato-csrft"] = csrf_tok
        try:
            r = session.get(url, headers=headers, timeout=7)
            if r.status_code == 403 and not is_api and not proxy_url:
                r = curl_requests.get(url, headers=headers, impersonate="safari15_5", timeout=7)
            if r.status_code != 200:
                return ""
            return r.text
        except Exception:
            return ""

    city_id = ZOMATO_CITY_IDS.get(city_slug)
    entity_id = city_id
    entity_type = "city"
    gps_sub_slug = ""

    loc_queries = []
    if lat is not None and lng is not None:
        loc_queries.append(f"https://www.zomato.com/webroutes/location/search?lat={lat}&lon={lng}")
    if live_cities:
        lc_q = urllib.parse.quote(live_cities[0].replace("-", " "))
        loc_queries.append(f"https://www.zomato.com/webroutes/location/search?q={lc_q}")
    elif locality_slugs:
        first_loc_text = locality_slugs[0].replace("-", " ")
        loc_q_str = urllib.parse.quote(f"{first_loc_text} {location}".strip())
        loc_queries.append(f"https://www.zomato.com/webroutes/location/search?q={loc_q_str}")

    for lq in loc_queries:
        loc_raw = z_get(lq, is_api=True)
        if loc_raw and loc_raw.strip().startswith("{"):
            try:
                loc_data = json.loads(loc_raw)
                sugs = loc_data.get("locationSuggestions") or loc_data.get("suggestions") or []
                if sugs:
                    best_loc = sugs[0]
                    city_id = best_loc.get("city_id") or best_loc.get("cityId") or city_id
                    entity_id = best_loc.get("entity_id") or best_loc.get("entityId") or city_id
                    entity_type = best_loc.get("entity_type") or best_loc.get("entityType") or "city"
                    order_u = (best_loc.get("order_url") or "").strip("/")
                    if order_u:
                        parts = order_u.split("/")
                        if parts and parts[0]:
                            city_slug = parts[0].lower()
                        if len(parts) >= 2 and parts[1] not in ("delivery", "restaurants"):
                            gps_sub_slug = parts[1].replace("-restaurants", "").lower()
                            for sp in _expand_town_spellings([gps_sub_slug]):
                                if sp and sp not in locality_slugs:
                                    locality_slugs.insert(0, sp)
                    break
            except Exception:
                pass

    raw_city_candidates = [city_slug]
    if gps_sub_slug:
        raw_city_candidates.append(gps_sub_slug)
    if location:
        raw_city_candidates.append(_sanitize_city_slug(location, brand))
    for lc in (live_cities or []):
        raw_city_candidates.append(_sanitize_city_slug(lc, brand))
    city_slug_options = _expand_town_spellings(raw_city_candidates)[:4]

    top_loc_text = locality_slugs[0].replace("-", " ") if locality_slugs else location

    def fetch_discovery_raw(task_tuple):
        kind, url_or_path, is_local = task_tuple
        if kind == "suggest":
            raw = z_get(url_or_path, is_api=True)
        else:
            enc_path = urllib.parse.quote(url_or_path)
            raw = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={enc_path}", is_api=True)
        return kind, is_local, raw

    def make_suggest_url(sq: str) -> str:
        params = f"q={urllib.parse.quote(sq)}"
        if lat is not None and lng is not None:
            params += f"&lat={lat}&lon={lng}"
        if city_id:
            params += f"&cityId={city_id}&entityType={entity_type}&entityId={entity_id}"
        return f"https://www.zomato.com/webroutes/search/autoSuggest?{params}"

    brand_tasks = []
    gen_tasks = []

    if brand:
        brand_tasks.append(("suggest", make_suggest_url(f"{brand} {top_loc_text}".strip()), True))
        brand_tasks.append(("suggest", make_suggest_url(brand), True))
        q_b = urllib.parse.quote(brand)
        if locality_slugs:
            brand_tasks.append(("page", f"/{city_slug}/{locality_slugs[0]}-restaurants?q={q_b}", True))
        brand_tasks.append(("page", f"/{city_slug}/restaurants?q={q_b}", False))

    gen_tasks.append(("suggest", make_suggest_url(f"{dish} {top_loc_text}".strip()), True))
    gen_tasks.append(("suggest", make_suggest_url(dish), True))
    q_d = urllib.parse.quote(dish)
    for loc_s in locality_slugs[:2]:
        gen_tasks.append(("page", f"/{city_slug}/{loc_s}-restaurants?q={q_d}", True))
    gen_tasks.append(("page", f"/{city_slug}/restaurants?q={q_d}", False))

    brand_outlets = []
    seen_brand_urls = set()
    general_outlets = []
    seen_gen_urls = set()

    all_tasks = [("b", t) for t in brand_tasks] + [("g", t) for t in gen_tasks]
    if all_tasks:
        with ThreadPoolExecutor(max_workers=6) as pool:
            disc_results = list(pool.map(lambda x: (x[0], fetch_discovery_raw(x[1])), all_tasks))
        for bucket, (_kind, is_local, raw) in disc_results:
            if not raw or not raw.strip().startswith("{"):
                continue
            try:
                parsed = json.loads(raw)
                if bucket == "b":
                    _collect_zomato_outlets_from_json(parsed, brand_outlets, seen_brand_urls, from_local_page=is_local)
                else:
                    _collect_zomato_outlets_from_json(parsed, general_outlets, seen_gen_urls, from_local_page=is_local)
            except Exception:
                pass

    for pe in (peer_entries or [])[:6]:
        pb_name = pe["name"]
        pb_loc = pe.get("locality") or ""
        pb_slugs = _brand_slug_variants(pb_name)
        if not pb_slugs:
            continue
        loc_options = _expand_area_text_to_slugs(pb_loc)[:2] or locality_slugs[:2]
        expanded_peer_locs = []
        for lo in loc_options:
            if lo not in expanded_peer_locs:
                expanded_peer_locs.append(lo)
            for cs in city_slug_options[:2]:
                if lo != cs and not lo.endswith(f"-{cs}"):
                    expanded_peer_locs.append(f"{lo}-{cs}")
        for c_sl in city_slug_options[:2]:
            for loc_s in expanded_peer_locs[:3]:
                u = f"https://www.zomato.com/{c_sl}/{pb_slugs[0]}-{loc_s}/order"
                if u not in seen_gen_urls:
                    seen_gen_urls.add(u)
                    general_outlets.append({
                        "url": u,
                        "name": pb_name,
                        "lat": None,
                        "lng": None,
                        "from_local": True,
                        "is_peer": True,
                    })

    def url_locality_rank(url_str: str) -> int:
        slug_body = _extract_zomato_rest_slug(url_str)
        for idx_l, ls in enumerate(locality_slugs):
            if slug_body.endswith(f"-{ls}") or f"-{ls}-" in slug_body:
                return idx_l
        return 50

    def outlet_proximity_score(outlet_dict) -> tuple:
        loc_rank = url_locality_rank(outlet_dict["url"])
        gps_dist = 99.0
        if lat is not None and lng is not None and outlet_dict.get("lat") and outlet_dict.get("lng"):
            gps_dist = round(_haversine_km(lat, lng, outlet_dict["lat"], outlet_dict["lng"]), 2)
        is_far = 1 if (gps_dist != 99.0 and gps_dist > MAX_DELIVERY_KM) else 0
        has_suffix_num = 1 if re.search(r"-\d+-[a-z]", outlet_dict["url"]) else 0
        eff_dist = gps_dist if gps_dist != 99.0 else (1.0 + loc_rank * 0.4 if loc_rank < 12 else 50.0)
        return (is_far, has_suffix_num, round(eff_dist, 1), loc_rank)

    def fetch_outlet_menu(store_url: str) -> dict:
        order_path = urllib.parse.urlparse(store_url).path
        enc_order = urllib.parse.quote(order_path)
        raw_data = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={enc_order}", is_api=True)
        is_blocked = bool(raw_data and "does not deliver" in raw_data.lower())
        all_dishes, meta = _extract_zomato_menu_and_meta(raw_data) if raw_data else ([], {})
        if not all_dishes:
            raw_html = z_get(store_url, is_api=False)
            if raw_html and "does not deliver" in raw_html.lower():
                is_blocked = True
            all_dishes, meta_h = _extract_zomato_menu_and_meta(raw_html) if raw_html else ([], {})
            if meta_h.get("lat") and not meta.get("lat"):
                meta = meta_h

        dist_km = 99.0
        if lat is not None and lng is not None and meta.get("lat") and meta.get("lng"):
            dist_km = round(_haversine_km(lat, lng, meta["lat"], meta["lng"]), 2)
        return {
            "url": store_url,
            "dishes": all_dishes,
            "is_blocked": is_blocked,
            "is_open": meta.get("is_open", True),
            "meta": meta,
            "dist_km": dist_km,
        }

    # Step 3: Target Brand Lookup
    if brand:
        b_variants = _brand_slug_variants(brand)
        candidate_objs = []
        seen_c = set()

        for o in brand_outlets:
            slug_part = _extract_zomato_rest_slug(o["url"])
            url_brand_ok = any(slug_part.startswith(bv + "-") or slug_part == bv for bv in b_variants)
            name_brand_ok = bool(o.get("name") and brands_are_same(o["name"], brand))
            if (url_brand_ok or name_brand_ok) and o["url"] not in seen_c:
                seen_c.add(o["url"])
                candidate_objs.append(o)

        for suffix in ("", "-1"):
            for c_sl in city_slug_options[:3]:
                for loc_s in locality_slugs[:12]:
                    for bv in b_variants:
                        u = f"https://www.zomato.com/{c_sl}/{bv}{suffix}-{loc_s}/order"
                        if u not in seen_c:
                            seen_c.add(u)
                            candidate_objs.append({"url": u, "name": "", "lat": None, "lng": None})

        candidate_objs.sort(key=outlet_proximity_score)
        ordered_urls = [c["url"] for c in candidate_objs[:20]]

        with ThreadPoolExecutor(max_workers=8) as pool:
            fetched_list = list(pool.map(fetch_outlet_menu, ordered_urls))

        valid_outlets = []
        for res in fetched_list:
            store_url = res["url"]
            all_dishes = res["dishes"]
            is_blocked = res["is_blocked"]
            is_open = res["is_open"]
            meta = res["meta"]
            dist_km = res["dist_km"]

            if not all_dishes:
                continue
            if dist_km != 99.0 and dist_km > MAX_DELIVERY_KM:
                continue

            actual_name = meta.get("name") or ""
            if actual_name and not brands_are_same(actual_name, brand):
                continue

            matches = filter_matching_dishes(all_dishes, dish, name_key="name")
            if not matches:
                continue

            matches.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
            loc_rank = url_locality_rank(store_url)
            loc_label = meta.get("locality") or ""
            if not loc_label:
                slug_body = _extract_zomato_rest_slug(store_url)
                for ls in locality_slugs:
                    if ls in slug_body:
                        loc_label = ls.replace("-", " ").title()
                        break

            base_brand = actual_name or format_brand_display(brand)
            disp_brand = format_rest_with_locality(base_brand, loc_label)

            valid_outlets.append({
                "rank": (0 if is_open else 1, 1 if is_blocked else 0, round(dist_km, 1), loc_rank),
                "disp_brand": disp_brand,
                "dist_km": dist_km,
                "is_open": is_open,
                "store_url": store_url,
                "matches": matches[:5],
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
                    "dish_name": exact_name,
                    "base_price": best["price"],
                    "delivery_fee": 40,
                    "packaging_fee": 20,
                    "platform_fee": 10,
                    "discount": 0,
                    "distance_km": chosen["dist_km"],
                    "is_open": chosen["is_open"],
                    "url": build_zomato_order_url(chosen["store_url"], exact_name),
                })

    # Step 4: Other Local Zomato Restaurants (within 8 km)
    if general_outlets:
        peer_list = [o for o in general_outlets if o.get("is_peer")]
        organic_list = [o for o in general_outlets if not o.get("is_peer")]
        organic_list.sort(key=outlet_proximity_score)

        to_check = []
        seen_rest = {canonical_brand_key(it["restaurant"]) for it in items}
        if brand:
            seen_rest.add(canonical_brand_key(brand))

        def enqueue_outlets(pool_objs, cap):
            added = 0
            for out_obj in pool_objs:
                if not out_obj.get("from_local") and url_locality_rank(out_obj["url"]) == 50 and out_obj.get("lat") is None:
                    continue
                store_url = out_obj["url"]
                slug_part = _extract_zomato_rest_slug(store_url)
                rest_title = out_obj["name"] or clean_name(re.sub(r"-\d+$", "", slug_part).replace("-", " ").title())
                r_key = canonical_brand_key(rest_title)
                if not r_key or r_key in seen_rest:
                    continue
                if brand and brands_are_same(rest_title, brand):
                    continue
                seen_rest.add(r_key)
                to_check.append((store_url, rest_title))
                added += 1
                if added >= cap:
                    break

        enqueue_outlets(peer_list, 5)
        enqueue_outlets(organic_list, 4)

        if to_check:
            with ThreadPoolExecutor(max_workers=7) as pool:
                fetched_gen = list(pool.map(lambda pair: (pair[1], fetch_outlet_menu(pair[0])), to_check[:9]))
            for rest_title, res in fetched_gen:
                dishes_found = res["dishes"]
                meta = res["meta"]
                dist_km = res["dist_km"]
                store_url = res["url"]
                is_open = res["is_open"]

                if not dishes_found:
                    continue
                if dist_km != 99.0 and dist_km > MAX_DELIVERY_KM:
                    continue
                matches = filter_matching_dishes(dishes_found, dish, name_key="name")
                if matches:
                    matches.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
                    best = matches[0]
                    final_title = meta.get("name") or rest_title
                    if brand and brands_are_same(final_title, brand):
                        continue
                    loc_label = meta.get("locality") or ""
                    final_title = format_rest_with_locality(final_title, loc_label)
                    items.append({
                        "app": "Zomato",
                        "query_dish": dish,
                        "restaurant": final_title,
                        "dish_name": best["name"],
                        "base_price": best["price"],
                        "delivery_fee": 40,
                        "packaging_fee": 20,
                        "platform_fee": 10,
                        "discount": 0,
                        "distance_km": dist_km,
                        "is_open": is_open,
                        "url": build_zomato_order_url(store_url, best["name"]),
                    })

    return items, warm_status, warm_err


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
):
    items, warm_status, warm_err = _run_zomato_session(
        dish, location, brand, area, lat, lng, target_areas, live_areas, live_cities, peer_entries, proxy_url=""
    )
    print(f"Zomato direct attempt: status={warm_status}, items={len(items)}, note={warm_err}")

    if not items:
        proxy_url = _get_working_zomato_proxy()
        if proxy_url:
            items, p_status, p_err = _run_zomato_session(
                dish, location, brand, area, lat, lng, target_areas, live_areas, live_cities, peer_entries, proxy_url=proxy_url
            )
            print(f"Zomato proxy attempt ({proxy_url}): status={p_status}, items={len(items)}, note={p_err}")
        else:
            print("Zomato proxy attempt: no live proxy available")

    return items


# ---------------- MAIN DYNAMIC RUNNER ----------------
async def fetch_all_prices(dish: str, location: str, brand: str = "", lat=None, lng=None, area: str = ""):
    if lat is None or lng is None:
        return []

    swiggy_res, live_areas, live_cities = await asyncio.to_thread(
        _fetch_swiggy_sync, dish, location, brand, lat, lng, area or location
    )

    target_areas = []
    peer_entries = []
    seen_pb = set()

    for it in (swiggy_res or []):
        base_r = strip_locality_tag(it.get("restaurant", ""))
        loc_r = (it.get("locality") or "").strip()
        if not base_r:
            continue
        if brand and brands_are_same(base_r, brand):
            if loc_r and loc_r not in target_areas:
                target_areas.append(loc_r)
            continue
        ck = canonical_brand_key(base_r)
        if ck and ck not in seen_pb:
            seen_pb.add(ck)
            peer_entries.append({"name": base_r, "locality": loc_r})
        if len(peer_entries) >= 6:
            break

    zomato_res = await asyncio.to_thread(
        _fetch_zomato_sync,
        dish,
        location,
        brand,
        area or location,
        lat,
        lng,
        target_areas,
        live_areas,
        live_cities,
        peer_entries,
    )

    combined = (swiggy_res or []) + (zomato_res or [])
    print(
        f"Live HTTP results ({area or location} | cities={live_cities} | target_areas={target_areas} @ {lat},{lng}): "
        f"Swiggy={len(swiggy_res or [])}, Zomato={len(zomato_res or [])}"
    )
    return combined
