import asyncio
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import http.cookiejar
import json
import math
import random
import re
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

COMBO_PENALTY_KEYWORDS = [
    "+", "combo", "meal", "pack of", "set of", "puff",
    "fries", "coke", "pepsi", "drink", "beverage", "feast",
    "bucket", "box", "thali", "2 pcs", "2x", "buy 1", "platter",
    "party", "doubles", "6in1", "2in1", "4in1", "hamper",
]

UPSELL_KEYWORDS = [
    "double", "cheese burst", "dominoid", "volcano", "ultimate",
    "crown", "stuffed", "big big", "giant", "monster", "loaded",
    "schezwan", "tandoori", "makhani", "peri peri", "triple", "extra",
]

NON_VEG_WORDS = ["chicken", "mutton", "egg", "fish", "prawn", "meat", "keema", "pepperoni", "sausage", "non-veg"]

DISH_MODIFIER_WORDS = {
    "veg", "vegetable", "non", "nonveg", "crispy", "spicy", "classic", "regular",
    "reg", "cheese", "cheesy", "double", "extra", "special", "plain", "fried",
    "grilled", "baked", "roasted", "hot", "cold", "fresh", "tasty", "peri",
    "masala", "butter", "tandoori", "schezwan", "mexican", "indian", "desi",
    "mini", "small", "medium", "large", "big", "king", "jumbo", "loaded",
    "stuffed", "dry", "gravy", "with", "and", "the", "for", "style", "deluxe",
    "steam", "steamed", "himalayan", "darjeeling", "pan", "tossed",
}

KNOWN_CATEGORIES = {
    "burger", "pizza", "biryani", "dosa", "idli", "momo", "cake", "sandwich",
    "pasta", "noodles", "roll", "wrap", "paratha", "thali", "coffee", "chai",
    "fries", "waffle", "pav", "samosa", "shawarma", "taco", "sub", "manchurian",
    "maggi", "pulao", "khichdi", "shake", "brownie", "kulcha", "naan", "roti",
    "bhature", "dhokla", "vada", "uttapam", "salad", "soup", "quesadilla",
}

CATEGORY_SYNONYMS = {
    "burger": {"burger", "whopper", "mcveggie", "mcaloo", "mcspicy", "mcchicken", "zinger", "tikki"},
    "pizza": {"pizza", "margherita", "farmhouse", "dominoid", "calzone"},
    "roll": {"roll", "wrap", "frankie", "shawarma", "kathi"},
    "wrap": {"wrap", "roll", "frankie", "shawarma", "burrito"},
    "noodles": {"noodle", "hakka", "chowmein"},
    "momo": {"momo", "dimsum", "dumpling"},
}

EXCLUSIVE_DISH_BRANDS = {
    "mcaloo": "mcdonald",
    "mcveggie": "mcdonald",
    "mcchicken": "mcdonald",
    "mcspicy": "mcdonald",
    "mcpuff": "mcdonald",
    "mcflurry": "mcdonald",
    "maharaja mac": "mcdonald",
    "whopper": "burger king",
    "bk classic": "burger king",
    "zinger": "kfc",
    "chizza": "kfc",
    "chicken dominator": "domino",
    "peppy paneer": "domino",
    "indie tandoori": "domino",
}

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
    exact = re.sub(r"\s+", " ", (dish_name or "")).strip().rstrip(".,- ")
    phrase = exact or clean_highlight_phrase(dish_name)
    if not phrase or not url:
        return url
    base = url.split("#")[0]
    encoded = urllib.parse.quote(phrase).replace("-", "%2D")
    return f"{base}#:~:text={encoded}"


def get_exclusive_owner(dish_name: str) -> str:
    low = (dish_name or "").lower()
    for kw, owner in EXCLUSIVE_DISH_BRANDS.items():
        if kw in low:
            return owner
    return ""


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


def _stem(word: str) -> str:
    w = (word or "").lower().strip()
    if len(w) > 3 and w.endswith("es") and w not in ("cheese", "fries", "noodles"):
        return w[:-2]
    if len(w) > 3 and w.endswith("s") and w not in ("fries", "noodles"):
        return w[:-1]
    return w


def _tokenize_stems(text: str) -> set:
    tokens = [w for w in re.sub(r"[^a-z0-9\s]", " ", (text or "").lower()).split() if len(w) > 2]
    stems = set(tokens)
    for t in tokens:
        stems.add(_stem(t))
    return stems


def get_main_category(dish: str) -> str:
    q_stems = _tokenize_stems(dish)
    for cat in KNOWN_CATEGORIES:
        if cat in q_stems or _stem(cat) in q_stems:
            return cat
    words = [w for w in re.sub(r"[^a-z0-9\s]", "", (dish or "").lower()).split() if len(w) > 2]
    return words[-1] if words else (dish or "").lower().strip()


def _has_combo_keyword(dish_name: str, user_query: str) -> bool:
    d = (dish_name or "").lower()
    q = (user_query or "").lower()
    return any(kw in d and kw not in q for kw in COMBO_PENALTY_KEYWORDS)


def _is_hard_mismatch(dish_name: str, user_query: str) -> bool:
    d = (dish_name or "").lower()
    q = (user_query or "").lower()

    if not any(nv in q for nv in NON_VEG_WORDS):
        if any(nv in d for nv in NON_VEG_WORDS):
            return True

    main_cat = get_main_category(user_query)
    if main_cat == "pizza" and any(w in d for w in ["sandwich", "burger", "pasta", "roll", "wrap", "toast", "dip", "bottle", "pepsi", "coke"]):
        return True
    if main_cat == "burger" and any(w in d for w in ["pizza", "sandwich", "biryani", "pasta", "quesadilla", "manchurian", "dip", "coke", "pepsi"]):
        return True
    if main_cat == "biryani" and any(w in d for w in ["pizza", "burger", "sandwich", "waffle", "cake", "ice cream", "shake"]):
        return True
    if main_cat == "momo" and any(w in d for w in ["pizza", "burger", "biryani", "dosa", "idli", "cake", "shake"]):
        return True

    return False


def is_valid_dish_match(dish_name: str, user_query: str, allow_combos: bool = False) -> bool:
    if not dish_name or _is_hard_mismatch(dish_name, user_query):
        return False
    if not allow_combos and _has_combo_keyword(dish_name, user_query):
        return False

    d_stems = _tokenize_stems(dish_name)
    q_tokens = [w for w in re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).split() if len(w) > 2 and w not in ("and", "the", "for", "with")]
    if not q_tokens:
        return True

    q_stems = _tokenize_stems(user_query)
    matched_cats = [cat for cat in KNOWN_CATEGORIES if cat in q_stems or _stem(cat) in q_stems]
    for cat in matched_cats:
        allowed = CATEGORY_SYNONYMS.get(cat, {cat, _stem(cat)})
        if not any(a in d_stems for a in allowed):
            return False

    core_words = [w for w in q_tokens if w not in DISH_MODIFIER_WORDS and _stem(w) not in DISH_MODIFIER_WORDS]
    if core_words:
        for cw in core_words:
            cw_stem = _stem(cw)
            allowed = CATEGORY_SYNONYMS.get(cw_stem, {cw, cw_stem})
            if any(a in d_stems for a in allowed):
                return True
        return False

    return any(w in d_stems or _stem(w) in d_stems for w in q_tokens)


def filter_matching_dishes(dishes: list, user_query: str, name_key: str = "name") -> list:
    strict = [d for d in dishes if is_valid_dish_match(d[name_key], user_query, allow_combos=False)]
    if strict:
        return strict
    return [d for d in dishes if is_valid_dish_match(d[name_key], user_query, allow_combos=True)]


def dish_rank_key(dish_name: str, user_query: str, price: float, dist_km: float = 0.0, is_open: bool = True) -> tuple:
    d_clean = re.sub(r"[^a-z0-9\s]", " ", (dish_name or "").lower()).strip()
    d_clean = re.sub(r"\s+", " ", d_clean)
    q_clean = re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).strip()
    q_clean = re.sub(r"\s+", " ", q_clean)

    d_base = re.sub(r"\b(regular|reg|classic|small|personal)\b", "", d_clean).strip()
    d_base = re.sub(r"\s+", " ", d_base)

    d_stems = _tokenize_stems(dish_name)
    q_words = [w for w in q_clean.split() if len(w) > 2 and w != "and"]
    matched_count = sum(1 for w in q_words if w in d_stems or _stem(w) in d_stems)
    missing = max(0, len(q_words) - matched_count)

    upsell_pen = sum(1 for kw in UPSELL_KEYWORDS if kw in d_clean and kw not in q_clean)
    addon_pen = sum(1 for kw in COMBO_PENALTY_KEYWORDS if kw in d_clean and kw not in q_clean)

    if d_clean == q_clean or d_base == q_clean:
        exact_tier = 0
    elif d_base == q_clean.replace(" pizza", "").strip() and "pizza" in q_clean:
        exact_tier = 0
    elif missing == 0 and upsell_pen == 0 and addon_pen == 0:
        exact_tier = 1
    elif missing == 0:
        exact_tier = 2
    else:
        exact_tier = 3

    extra_words = abs(len(d_base.split()) - len(q_clean.split()))
    return (0 if is_open else 1, addon_pen, exact_tier, upsell_pen, missing, round(dist_km, 1), extra_words, price)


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
        first_c = re.sub(r"[^a-z0-9]+", "-", live_cities[0].lower().strip()).strip("-")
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
    return re.sub(r"[^a-z0-9]+", "-", low).strip("-")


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
    """Cleanly extracts Zomato locality slugs without polluting with road/building words."""
    cleaned = re.sub(r"\b\d{6}\b", "", (text or "").lower())
    cleaned = re.sub(r"[^a-z0-9\s-]", " ", cleaned)
    words = [w for w in cleaned.split() if w]
    if not words:
        return []

    # Skip obvious street/road/building segments like "Khotachi Wadi Road" or "Dahanu Railway Station"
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

    return out


# ---------------- 1. SWIGGY ALL-INDIA LIVE ENGINE (OPEN/CLOSED + NEAREST) ----------------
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


def _record_swiggy_city(rest_info: dict, city_counter: Counter):
    slugs = rest_info.get("slugs") if isinstance(rest_info.get("slugs"), dict) else {}
    c_slug = (slugs.get("city") or "").strip().lower()
    if c_slug and len(c_slug) >= 3:
        city_counter[c_slug] += 1


def extract_swiggy_candidates(
    obj,
    candidates,
    area_counter: Counter,
    city_counter: Counter,
    raw_city_slug: str,
    user_lat=None,
    user_lng=None,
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
                    _record_swiggy_city(rest_info, city_counter)
                    area_name = clean_name(rest_info.get("areaName") or "")
                    loc_name = clean_name(rest_info.get("locality") or "")
                    if area_name and len(area_name) >= 3:
                        area_counter[area_name] += 1
                    elif loc_name and len(loc_name) >= 3:
                        area_counter[loc_name] += 1

                    dish_clean = clean_name(info.get("name"))
                    locality = area_name or loc_name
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
            extract_swiggy_candidates(v, candidates, area_counter, city_counter, raw_city_slug, user_lat, user_lng, current_rest)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_candidates(item, candidates, area_counter, city_counter, raw_city_slug, user_lat, user_lng, current_rest)


def extract_swiggy_restaurants(obj, out_list: list, seen_ids: set, area_counter: Counter, city_counter: Counter, user_lat=None, user_lng=None):
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("id") and info.get("name") and (info.get("cuisines") or info.get("avgRating")):
            rid = str(info["id"]).strip()
            if rid and rid not in seen_ids:
                dist_km = _swiggy_rest_distance(info, user_lat, user_lng)
                if _is_swiggy_rest_in_range(info, dist_km):
                    seen_ids.add(rid)
                    _record_swiggy_city(info, city_counter)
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
            extract_swiggy_restaurants(v, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_restaurants(item, out_list, seen_ids, area_counter, city_counter, user_lat, user_lng)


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
            best_b = brand_pool[0]
            seen_brands.add(canonical_brand_key(best_b.get("raw_restaurant", best_b["restaurant"])))
            selected.append(best_b)

    other_pool = list(valid_pool)
    other_pool.sort(
        key=lambda x: dish_rank_key(
            x["dish_name"], dish, x["base_price"], x.get("distance_km", 99.0), x.get("is_open", True)
        )
    )

    for c in other_pool:
        r_key = canonical_brand_key(c.get("raw_restaurant", c["restaurant"]))
        if r_key in seen_brands:
            continue
        seen_brands.add(r_key)
        selected.append(c)
        if len(selected) >= limit:
            break

    return [
        {
            "app": "Swiggy",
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
    raw_city_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")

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
            extract_swiggy_candidates(data_b, cand_b, area_counter, city_counter, raw_city_slug, lat, lng)
            picked_b = pick_swiggy_items(cand_b, dish, brand=brand, limit=4)
            add_items(picked_b)
            has_target_brand = any(brands_are_same(it["restaurant"], brand) for it in results)

        if not has_target_brand:
            data_r = call_search(brand, tab="RESTAURANT")
            if data_r and not is_swiggy_unserviceable(data_r):
                rests = []
                extract_swiggy_restaurants(data_r, rests, set(), area_counter, city_counter, lat, lng)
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
                        best = matches[0]
                        r_info = r_obj["info"]
                        locality = clean_name(r_info.get("areaName") or r_info.get("locality") or "")
                        r_name = clean_name(r_info.get("name", format_brand_display(brand)))
                        disp_rest = format_rest_with_locality(r_name, locality)
                        add_items([{
                            "app": "Swiggy",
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
                        }])
                        break

    data_g = call_search(dish, tab="DISH")
    if data_g and not is_swiggy_unserviceable(data_g):
        cand_g = []
        extract_swiggy_candidates(data_g, cand_g, area_counter, city_counter, raw_city_slug, lat, lng)
        add_items(pick_swiggy_items(cand_g, dish, brand=brand, limit=8))

    top_areas = [name for name, _ in area_counter.most_common(6)]
    top_cities = [c for c, _ in city_counter.most_common(3)]
    return results, top_areas, top_cities


# ---------------- 2. ZOMATO ALL-INDIA DYNAMIC ENGINE (USER AREA #1 PRIORITY) ----------------
def _build_dynamic_locality_slugs(target_areas: list, live_areas: list, live_cities: list, area: str, location: str = "") -> list:
    slugs = []

    def push_raw(s: str):
        s = re.sub(r"-+", "-", (s or "").lower().strip("-"))
        if s and len(s) >= 3 and s not in slugs:
            slugs.append(s)

    def push_many(text: str):
        for s in _expand_area_text_to_slugs(text):
            if s not in slugs:
                slugs.append(s)

    # 1. Exact locality of the target brand from Swiggy (if found)
    for ta in (target_areas or []):
        push_many(ta)

    # 2. User's OWN delivery area (e.g. 'Girgaon' from 'Khotachi Wadi Road, Girgaon') — ALWAYS top priority!
    for seg in (area or "").split(","):
        push_many(seg)

    # 3. Live nearby deliverable neighborhoods from Swiggy
    for la in (live_areas or []):
        push_many(la)

    # 4. Tier-2/3 city locality fallbacks (e.g. 'dahanu-locality', 'dahanu')
    for lc in (live_cities or []):
        push_raw(f"{lc}-locality")
        push_raw(lc)

    if location:
        push_many(location)
        loc_s = re.sub(r"[^a-z0-9]+", "-", location.lower().strip()).strip("-")
        if loc_s:
            push_raw(f"{loc_s}-locality")

    return slugs[:10]


def _brand_slug_variants(brand: str) -> list:
    raw = re.sub(r"['’`]", "", (brand or "").lower())
    raw = re.sub(r"[^a-z0-9\s]", " ", raw).strip()
    s1 = re.sub(r"\s+", "-", raw)

    # Exact canonical slugs for major chains so we don't waste probes on duplicates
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
    if "kfc" == s1:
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
    items = []
    city_slug = _resolve_initial_zomato_city_slug(location, live_cities, lat, lng)
    if not city_slug:
        return items

    locality_slugs = _build_dynamic_locality_slugs(target_areas, live_areas, live_cities, area, location)
    session = curl_requests.Session(impersonate="chrome")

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

    def z_get(url: str, is_api: bool = False) -> str:
        headers = {
            "Accept": "application/json, text/plain, */*" if is_api else "text/html,application/xhtml+xml,*/*",
            "Accept-Language": "en-IN,en;q=0.9",
            "Referer": f"https://www.zomato.com/{city_slug}/delivery",
        }
        if is_api:
            headers["x-requested-with"] = "XMLHttpRequest"
        try:
            r = session.get(url, headers=headers, timeout=5)
            if r.status_code != 200:
                return ""
            return r.text
        except Exception:
            return ""

    city_id = ZOMATO_CITY_IDS.get(city_slug)
    entity_id = city_id
    entity_type = "city"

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
                            sub_slug = parts[1].replace("-restaurants", "")
                            if sub_slug and sub_slug not in locality_slugs:
                                locality_slugs.insert(1 if target_areas else 0, sub_slug)
                    break
            except Exception:
                pass

    city_slug_options = [city_slug]
    for lc in (live_cities or []):
        lc_clean = re.sub(r"[^a-z0-9]+", "-", lc.lower().strip()).strip("-")
        if lc_clean and lc_clean not in city_slug_options:
            city_slug_options.append(lc_clean)

    top_loc_text = locality_slugs[0].replace("-", " ") if locality_slugs else location
    is_exclusive = bool(get_exclusive_owner(dish))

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

    if not is_exclusive:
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

    if not is_exclusive:
        for pe in (peer_entries or [])[:6]:
            pb_name = pe["name"]
            pb_loc = pe.get("locality") or ""
            pb_slugs = _brand_slug_variants(pb_name)
            if not pb_slugs:
                continue
            loc_options = _expand_area_text_to_slugs(pb_loc)[:2] or locality_slugs[:2]
            for c_sl in city_slug_options[:2]:
                for loc_s in loc_options:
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
        eff_dist = gps_dist if gps_dist != 99.0 else (1.0 + loc_rank * 0.4 if loc_rank < 10 else 50.0)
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

    # Step 3: Target Brand Lookup (Open + Nearest GPS within 8 km)
    if brand:
        b_variants = _brand_slug_variants(brand)
        candidate_objs = []
        seen_c = set()

        for suffix in ("", "-1", "-2"):
            for c_sl in city_slug_options[:2]:
                for loc_s in locality_slugs[:8]:
                    for bv in b_variants:
                        u = f"https://www.zomato.com/{c_sl}/{bv}{suffix}-{loc_s}/order"
                        if u not in seen_c:
                            seen_c.add(u)
                            candidate_objs.append({"url": u, "name": "", "lat": None, "lng": None})

        for o in brand_outlets:
            slug_part = _extract_zomato_rest_slug(o["url"])
            url_brand_ok = any(slug_part.startswith(bv + "-") or slug_part == bv for bv in b_variants)
            name_brand_ok = bool(o.get("name") and brands_are_same(o["name"], brand))
            if (url_brand_ok or name_brand_ok) and o["url"] not in seen_c:
                seen_c.add(o["url"])
                candidate_objs.append(o)

        candidate_objs.sort(key=outlet_proximity_score)
        ordered_urls = [c["url"] for c in candidate_objs[:12]]

        with ThreadPoolExecutor(max_workers=6) as pool:
            fetched_list = list(pool.map(fetch_outlet_menu, ordered_urls))

        valid_picks = []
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
            best = matches[0]
            exact_name = clean_name(best["name"])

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

            valid_picks.append({
                "rank": (0 if is_open else 1, 1 if is_blocked else 0, round(dist_km, 1), loc_rank),
                "item": {
                    "app": "Zomato",
                    "restaurant": disp_brand,
                    "dish_name": exact_name,
                    "base_price": best["price"],
                    "delivery_fee": 40,
                    "packaging_fee": 20,
                    "platform_fee": 10,
                    "discount": 0,
                    "distance_km": dist_km,
                    "is_open": is_open,
                    "url": build_zomato_order_url(store_url, exact_name),
                },
            })

        if valid_picks:
            valid_picks.sort(key=lambda p: p["rank"])
            items.append(valid_picks[0]["item"])

    # Step 4: Other Local Zomato Restaurants (within 8 km)
    if not is_exclusive and general_outlets:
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
            with ThreadPoolExecutor(max_workers=6) as pool:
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
