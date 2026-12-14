import asyncio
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

from matcher import brands_are_same, canonical_brand_key, AMBIGUOUS_BRAND_WORDS

ZOMATO_CITY_IDS = {
    "ncr": 1, "delhi": 1, "kolkata": 2, "mumbai": 3, "bangalore": 4,
    "bengaluru": 4, "pune": 5, "hyderabad": 6, "chennai": 7, "lucknow": 8,
    "kochi": 9, "jaipur": 10, "ahmedabad": 11, "chandigarh": 12, "goa": 13,
    "indore": 14, "nashik": 16, "ludhiana": 20, "guwahati": 21, "amritsar": 22,
    "kanpur": 23, "allahabad": 24, "prayagraj": 24, "aurangabad": 25,
    "bhopal": 26, "ranchi": 27, "visakhapatnam": 28, "bhubaneswar": 29,
    "coimbatore": 30, "mangalore": 31, "vadodara": 32, "nagpur": 33,
    "agra": 34, "dehradun": 35, "mysore": 36, "puducherry": 37, "surat": 38,
    "varanasi": 39, "patna": 40, "udaipur": 11052, "rajkot": 11290,
    "jodhpur": 11301, "trivandrum": 11296, "thiruvananthapuram": 11296,
    "vijayawada": 11300, "raipur": 11310, "madurai": 11295, "jalandhar": 11308,
}

ZOMATO_METRO_MAP = {
    "mumbai": {
        "mumbai", "palghar", "boisar", "vasai", "virar", "nalasopara", "nallasopara",
        "thane", "navi mumbai", "vashi", "nerul", "belapur", "kharghar", "panvel",
        "kalyan", "dombivli", "dombivali", "ulhasnagar", "ambernath", "badlapur",
        "mira road", "bhayandar", "bhiwandi", "juhu", "andheri", "bandra",
        "vile parle", "santacruz", "khar", "borivali", "kandivali", "malad",
        "goregaon", "jogeshwari", "dahisar", "dadar", "matunga", "sion", "kurla",
        "ghatkopar", "powai", "chembur", "mulund", "bhandup", "worli", "parel",
        "lower parel", "colaba", "fort", "girgaon", "charni road", "csmt", "kala ghoda",
        "churchgate", "marine lines", "nariman point", "byculla",
    },
    "ncr": {
        "delhi", "new delhi", "ncr", "noida", "greater noida", "gurgaon",
        "gurugram", "faridabad", "ghaziabad", "dwarka", "saket", "rohini",
        "connaught place", "hauz khas", "lajpat nagar", "indrapuram", "indirapuram",
    },
    "bangalore": {
        "bangalore", "bengaluru", "whitefield", "electronic city", "yelahanka",
        "koramangala", "indiranagar", "hsr layout", "btm layout", "marathahalli",
        "jayanagar", "malleshwaram", "bellandur", "hebbal", "sarjapur",
    },
    "pune": {
        "pune", "pimpri", "chinchwad", "pimpri chinchwad", "hinjewadi", "wakad",
        "baner", "koregaon park", "viman nagar", "kothrud", "kalyani nagar",
        "hadapsar", "aundh", "kharadi", "magarpatta",
    },
    "hyderabad": {
        "hyderabad", "secunderabad", "cyberabad", "gachibowli", "madhapur",
        "hitech city", "banjara hills", "jubilee hills", "kondapur", "kukatpally",
    },
    "chennai": {
        "chennai", "adyar", "anna nagar", "velachery", "t nagar", "tambaram",
        "omr", "porur", "mylapore", "guindy", "nungambakkam",
    },
    "kolkata": {
        "kolkata", "howrah", "salt lake", "new town", "park street", "ballygunge",
        "dum dum", "rajarhat", "behala", "garia",
    },
    "ahmedabad": {"ahmedabad", "gandhinagar", "sg highway", "navrangpura", "prahlad nagar", "bopal"},
    "chandigarh": {"chandigarh", "mohali", "panchkula", "zirakpur"},
    "surat": {"surat", "vesu", "adajan", "piplod", "athwa", "city light", "varachha", "katargam", "pal"},
    "goa": {"goa", "panaji", "panjim", "margao", "mapusa", "calangute", "candolim", "vasco"},
    "kochi": {"kochi", "ernakulam", "kakkanad", "edappally", "fort kochi"},
}

NEIGHBORHOOD_HINTS = {
    "dahanu": ["dahanu-locality", "dahanu-city", "malyan"],
    "palghar": ["palghar", "palghar-west", "palghar-east", "vevoor", "mahim-road"],
    "boisar": ["boisar", "tarapur"],
    "vasai": ["vasai", "vasai-west", "vasai-east"],
    "virar": ["virar", "virar-west", "virar-east"],
    "kala ghoda": ["fort", "colaba", "churchgate", "nariman-point", "marine-lines", "csmt"],
    "fort": ["fort", "colaba", "churchgate", "marine-lines", "csmt"],
    "juhu": ["juhu", "vile-parle-east", "vile-parle-west", "santacruz-west", "khar-west", "andheri-west"],
    "vile parle": ["vile-parle-east", "vile-parle-west", "juhu", "santacruz-east", "andheri-east"],
    "girgaon": ["charni-road", "girgaon", "girgaum", "opera-house", "marine-lines", "grant-road"],
    "chowpatty": ["charni-road", "girgaon", "girgaum", "marine-lines", "walkeshwar"],
    "csmt": ["fort", "csmt", "churchgate", "marine-lines", "colaba"],
    "bandra": ["bandra-west", "bandra-east", "khar", "khar-west", "pali-hill"],
    "andheri": ["andheri-west", "andheri-east", "lokhandwala", "versova", "juhu"],
}

ADDON_KEYWORDS = [
    "+", "combo", "meal", "with ", "pack of", "set of", "puff",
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

CATEGORY_RULES = {
    "burger": {
        "allow": ["burger", "american", "fries", "wendy", "mcdonald", "kfc"],
        "block": ["misal", "lunch home", "biryani", "maharashtrian", "marathi", "south indian", "udupi", "thali", "sweets", "mithai", "chinese", "pizza"],
    },
    "pizza": {
        "allow": ["pizza", "pizzeria", "italian", "domino", "oven"],
        "block": ["mcdonald", "burger", "sandwich", "sando", "misal", "lunch home", "biryani", "maharashtrian", "south indian", "udupi", "thali", "sweets"],
    },
    "biryani": {
        "allow": ["biryani", "mughlai", "hyderabadi", "awadhi", "kebab", "lucknowi"],
        "block": ["pizza", "burger", "waffle", "ice cream", "bakery", "cafe", "sandwich"],
    },
    "dosa": {
        "allow": ["south indian", "dosa", "udupi", "idli", "tiffin"],
        "block": ["pizza", "burger", "chinese", "bakery"],
    },
    "momo": {
        "allow": ["momo", "tibetan", "chinese", "asian"],
        "block": ["south indian", "misal", "lunch home", "biryani", "sweets", "pizza"],
    },
    "cake": {
        "allow": ["bakery", "dessert", "cake", "pastry", "sweet"],
        "block": ["biryani", "lunch home", "misal", "chinese", "pizza", "burger"],
    },
}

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


def get_main_category(dish: str) -> str:
    low = dish.lower().strip()
    for cat in CATEGORY_RULES:
        if cat in low:
            return cat
    words = [w for w in re.sub(r"[^a-z0-9\s]", "", low).split() if len(w) > 2]
    return words[-1] if words else low


def is_unwanted_dish(dish_name: str, user_query: str) -> bool:
    d = dish_name.lower()
    q = user_query.lower()

    if not any(nv in q for nv in NON_VEG_WORDS):
        if any(nv in d for nv in NON_VEG_WORDS):
            return True

    main_cat = get_main_category(user_query)
    if main_cat == "pizza" and any(w in d for w in ["sandwich", "burger", "pasta", "roll", "wrap", "toast", "dip", "bottle", "pepsi", "coke"]):
        return True
    if main_cat == "burger" and any(w in d for w in ["pizza", "sandwich", "biryani", "pasta", "dip", "coke", "pepsi"]):
        return True

    for kw in ADDON_KEYWORDS:
        if kw in d and kw not in q:
            return True

    return False


def dish_relevance_score(dish_name: str, user_query: str) -> int:
    d = re.sub(r"[^a-z0-9\s]", " ", (dish_name or "").lower())
    q_words = [w for w in re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).split() if len(w) > 2 and w != "and"]
    if not q_words:
        return 1
    d_tokens = set(d.split())
    return sum(1 for w in q_words if w in d_tokens or w in d)


def dish_rank_key(dish_name: str, user_query: str, price: float, dist_km: float = 0.0) -> tuple:
    d_clean = re.sub(r"[^a-z0-9\s]", " ", (dish_name or "").lower()).strip()
    d_clean = re.sub(r"\s+", " ", d_clean)
    q_clean = re.sub(r"[^a-z0-9\s]", " ", (user_query or "").lower()).strip()
    q_clean = re.sub(r"\s+", " ", q_clean)

    d_base = re.sub(r"\b(regular|reg|classic|small|personal)\b", "", d_clean).strip()
    d_base = re.sub(r"\s+", " ", d_base)

    rel = dish_relevance_score(dish_name, user_query)
    q_words = [w for w in q_clean.split() if len(w) > 2 and w != "and"]
    missing = max(0, len(q_words) - rel)

    upsell_pen = sum(1 for kw in UPSELL_KEYWORDS if kw in d_clean and kw not in q_clean)
    addon_pen = sum(1 for kw in ADDON_KEYWORDS if kw in d_clean and kw not in q_clean)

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
    return (addon_pen, exact_tier, upsell_pen, missing, round(dist_km, 1), extra_words, price)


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


def _resolve_zomato_city_slug(location: str, area: str, lat=None, lng=None) -> str:
    combined = f"{location or ''} {area or ''}".lower()
    for metro_slug, towns in ZOMATO_METRO_MAP.items():
        for t in towns:
            if re.search(rf"\b{re.escape(t)}\b", combined):
                return metro_slug

    if lat is not None and lng is not None:
        if 18.85 <= lat <= 19.86 and 72.65 <= lng <= 73.30:
            return "mumbai"
        if 28.35 <= lat <= 28.90 and 76.80 <= lng <= 77.60:
            return "ncr"

    return re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")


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


# ---------------- 1. SWIGGY ALL-INDIA DELIVERABLE & DIRECT-MENU ENGINE ----------------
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
    fallback = f"https://www.swiggy.com/search?query={urllib.parse.quote_plus(f'{rest_name} {clean_dish}'.strip())}"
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


def _is_swiggy_rest_deliverable(rest_info: dict, dist_km: float) -> bool:
    if not rest_info:
        return True
    if rest_info.get("availability", {}).get("opened") is False:
        return False
    if rest_info.get("unserviceable") is True:
        return False
    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
    serviceability = str(sla.get("serviceability") or "").upper()
    if serviceability and serviceability != "SERVICEABLE":
        return False
    if dist_km > 15 and dist_km != 99.0:
        return False
    return True


def extract_swiggy_candidates(obj, candidates, raw_city_slug: str, user_lat=None, user_lng=None, current_rest=None):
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
                    if not _is_swiggy_rest_deliverable(rest_info, dist_km):
                        return

                    dish_clean = clean_name(info.get("name"))
                    locality = clean_name(rest_info.get("locality") or rest_info.get("areaName") or "")
                    rest_name = clean_name(rest_info.get("name", "Swiggy Restaurant"))
                    display_rest = f"{rest_name} ({locality})" if locality and locality.lower() not in rest_name.lower() else rest_name

                    candidates.append({
                        "dish_name": dish_clean,
                        "restaurant": display_rest,
                        "raw_restaurant": rest_name,
                        "base_price": price,
                        "distance_km": dist_km,
                        "url": build_swiggy_direct_url(rest_info, dish_clean, raw_city_slug),
                    })
                    return

        for v in obj.values():
            extract_swiggy_candidates(v, candidates, raw_city_slug, user_lat, user_lng, current_rest)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_candidates(item, candidates, raw_city_slug, user_lat, user_lng, current_rest)


def extract_swiggy_restaurants(obj, out_list: list, seen_ids: set, user_lat=None, user_lng=None):
    """Finds deliverable restaurants from Swiggy RESTAURANT tab for direct menu fetch."""
    if isinstance(obj, dict):
        info = obj.get("info")
        if isinstance(info, dict) and info.get("id") and info.get("name") and (info.get("cuisines") or info.get("avgRating")):
            rid = str(info["id"]).strip()
            if rid and rid not in seen_ids:
                dist_km = _swiggy_rest_distance(info, user_lat, user_lng)
                if _is_swiggy_rest_deliverable(info, dist_km):
                    seen_ids.add(rid)
                    out_list.append({"id": rid, "info": info, "distance_km": dist_km})
        for v in obj.values():
            extract_swiggy_restaurants(v, out_list, seen_ids, user_lat, user_lng)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_restaurants(item, out_list, seen_ids, user_lat, user_lng)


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
    clean_pool = [c for c in candidates if not is_unwanted_dish(c["dish_name"], dish)]
    if not clean_pool:
        clean_pool = candidates

    selected = []
    seen_brands = set()

    if brand.strip():
        brand_pool = [
            c for c in clean_pool
            if brands_are_same(c.get("raw_restaurant", c["restaurant"]), brand) and dish_relevance_score(c["dish_name"], dish) >= 1
        ]
        if not brand_pool:
            brand_pool = [
                c for c in candidates
                if brands_are_same(c.get("raw_restaurant", c["restaurant"]), brand) and dish_relevance_score(c["dish_name"], dish) >= 1
            ]

        if brand_pool:
            brand_pool.sort(key=lambda x: dish_rank_key(x["dish_name"], dish, x["base_price"], x.get("distance_km", 99.0)))
            best_b = brand_pool[0]
            seen_brands.add(canonical_brand_key(best_b.get("raw_restaurant", best_b["restaurant"])))
            selected.append(best_b)

    other_pool = [c for c in clean_pool if dish_relevance_score(c["dish_name"], dish) >= 1]
    if not other_pool:
        other_pool = clean_pool

    other_pool.sort(key=lambda x: dish_rank_key(x["dish_name"], dish, x["base_price"], x.get("distance_km", 99.0)))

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
            "dish_name": item["dish_name"],
            "base_price": item["base_price"],
            "delivery_fee": 35,
            "packaging_fee": 20,
            "platform_fee": 10,
            "discount": 0,
            "distance_km": item.get("distance_km", 99.0),
            "url": item["url"],
        }
        for item in selected
    ]


def _fetch_swiggy_sync(dish: str, location: str, brand: str, lat: float, lng: float, area: str):
    results = []
    seen_keys = set()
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
            extract_swiggy_candidates(data_b, cand_b, raw_city_slug, lat, lng)
            picked_b = pick_swiggy_items(cand_b, dish, brand=brand, limit=4)
            add_items(picked_b)
            has_target_brand = any(brands_are_same(it["restaurant"], brand) for it in results)

        # Direct Restaurant Menu Fallback: guarantees exact brand (e.g. Burger King in Kala Ghoda)
        if not has_target_brand:
            data_r = call_search(brand, tab="RESTAURANT")
            if data_r and not is_swiggy_unserviceable(data_r):
                rests = []
                extract_swiggy_restaurants(data_r, rests, set(), lat, lng)
                matching_rests = [r for r in rests if brands_are_same(r["info"].get("name", ""), brand)]
                matching_rests.sort(key=lambda r: r["distance_km"])

                for r_obj in matching_rests[:2]:
                    menu_url = (
                        f"https://www.swiggy.com/dapi/menu/pl?page-type=REGULAR_MENU&complete-menu=true"
                        f"&lat={lat}&lng={lng}&restaurantId={r_obj['id']}"
                    )
                    menu_data = call_json(menu_url, referer="https://www.swiggy.com/")
                    if not menu_data:
                        continue
                    dishes_found = []
                    extract_swiggy_menu_dishes(menu_data, dishes_found, set())
                    matches = [d for d in dishes_found if dish_relevance_score(d["name"], dish) > 0]
                    clean_m = [m for m in matches if not is_unwanted_dish(m["name"], dish)]
                    pool_m = clean_m if clean_m else matches
                    if pool_m:
                        pool_m.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
                        best = pool_m[0]
                        r_info = r_obj["info"]
                        locality = clean_name(r_info.get("locality") or r_info.get("areaName") or "")
                        r_name = clean_name(r_info.get("name", format_brand_display(brand)))
                        disp_rest = f"{r_name} ({locality})" if locality and locality.lower() not in r_name.lower() else r_name
                        add_items([{
                            "app": "Swiggy",
                            "restaurant": disp_rest,
                            "dish_name": best["name"],
                            "base_price": best["price"],
                            "delivery_fee": 35,
                            "packaging_fee": 20,
                            "platform_fee": 10,
                            "discount": 0,
                            "distance_km": r_obj["distance_km"],
                            "url": build_swiggy_direct_url(r_info, best["name"], raw_city_slug),
                        }])
                        break

    data_g = call_search(dish, tab="DISH")
    if data_g and not is_swiggy_unserviceable(data_g):
        cand_g = []
        extract_swiggy_candidates(data_g, cand_g, raw_city_slug, lat, lng)
        add_items(pick_swiggy_items(cand_g, dish, brand=brand, limit=8))

    return results


# ---------------- 2. ZOMATO ALL-INDIA NEAREST-OUTLET ENGINE ----------------
def _expand_locality_slugs(area: str, location: str = "") -> list:
    combined = f"{location or ''} {area or ''}".lower()
    slugs = []

    def push(s: str):
        s = re.sub(r"[^a-z0-9-]+", "-", (s or "").lower()).strip("-")
        if s and len(s) >= 3 and s not in slugs:
            slugs.append(s)

    for key, hints in NEIGHBORHOOD_HINTS.items():
        if key in combined:
            for h in hints:
                push(h)

    # Extract specific sublocalities from user's area string first
    ignore_states = {
        "india", "maharashtra", "gujarat", "karnataka", "delhi", "tamil nadu",
        "telangana", "west bengal", "uttar pradesh", "rajasthan", "madhya pradesh",
        "kerala", "punjab", "haryana", "bihar", "odisha", "assam", "goa",
    }
    for seg in (area or "").split(","):
        seg_clean = re.sub(r"\b\d{6}\b", "", seg).strip()
        if seg_clean and seg_clean.lower() not in ignore_states:
            push(seg_clean)

    if location:
        push(location)
        push(f"{location}-locality")

    return slugs[:8]


def _brand_slug_variants(brand: str) -> list:
    """Builds exact Zomato restaurant slug prefixes without ever collapsing to ambiguous words."""
    raw = re.sub(r"['’`]", "", (brand or "").lower())
    raw = re.sub(r"[^a-z0-9\s]", " ", raw).strip()
    s1 = re.sub(r"\s+", "-", raw)
    variants = [s1] if s1 else []

    # Only strip trailing food suffix when the remaining brand prefix is unique (e.g. dominos-pizza -> dominos)
    no_suffix = re.sub(r"-(pizza|pizzas|burgers|burger|biryani|coffee|bakery)$", "", s1)
    if no_suffix and no_suffix != s1 and len(no_suffix) >= 5 and no_suffix.replace("-", " ") not in AMBIGUOUS_BRAND_WORDS:
        variants.append(no_suffix)

    if "domino" in s1 and "dominos-pizza" not in variants:
        variants.insert(0, "dominos-pizza")
    if "mcdonald" in s1 and "mcdonalds" not in variants:
        variants.insert(0, "mcdonalds")
    if "burger-king" in s1 or s1 == "bk":
        variants = ["burger-king"]
    if "pizza-hut" in s1:
        variants = ["pizza-hut"]

    return variants


def _parse_zomato_price(val) -> float:
    if isinstance(val, (int, float)) and val > 0:
        return float(val)
    if isinstance(val, str):
        m = re.search(r"(\d+(?:\.\d+)?)", val.replace(",", ""))
        if m:
            return float(m.group(1))
    return 0.0


def _extract_zomato_rest_meta(data: dict) -> dict:
    meta = {"name": "", "locality": "", "lat": None, "lng": None}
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


def _collect_zomato_outlets_from_json(obj, out_list: list, seen_urls: set):
    if isinstance(obj, dict):
        res_url = obj.get("orderUrl") or obj.get("resUrl") or obj.get("url") or obj.get("clickUrl") or obj.get("pageUrl") or ""
        if isinstance(res_url, str):
            m = re.match(r"^(?:https?://www\.zomato\.com)?/([a-z0-9-]+)/([a-z0-9-]+)(?:/(?:order|info|menu))?(?:\?.*)?$", res_url.strip(), flags=re.I)
            if m:
                c_part, r_part = m.group(1).lower(), m.group(2).lower()
                bad_city = {"webroutes", "php", "mobile", "partner", "blog", "who-we-are", "contact"}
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
                        })
        for v in obj.values():
            _collect_zomato_outlets_from_json(v, out_list, seen_urls)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_outlets_from_json(it, out_list, seen_urls)


def _extract_zomato_menu_and_meta(text: str):
    dishes = []
    seen = set()
    meta = {"name": "", "locality": "", "lat": None, "lng": None}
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


def _fetch_zomato_sync(dish: str, location: str, brand: str, area: str, lat: float = None, lng: float = None):
    items = []
    city_slug = _resolve_zomato_city_slug(location, area, lat, lng)
    if not city_slug:
        return items

    locality_slugs = _expand_locality_slugs(area, location)
    session = curl_requests.Session(impersonate="chrome")

    if lat is not None and lng is not None:
        session.cookies.set("lat", str(lat), domain=".zomato.com", path="/")
        session.cookies.set("lon", str(lng), domain=".zomato.com", path="/")
        zloc_payload = urllib.parse.quote(json.dumps({
            "lat": lat,
            "lon": lng,
            "address": area or location,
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
            r = session.get(url, headers=headers, timeout=6)
            if r.status_code != 200:
                return ""
            return r.text
        except Exception:
            return ""

    # Step 1: Dynamically resolve Zomato's TRUE city_slug, city_id, and sublocality for ANY Indian city
    city_id = ZOMATO_CITY_IDS.get(city_slug)
    entity_id = city_id
    entity_type = "city"

    loc_queries = []
    if lat is not None and lng is not None:
        loc_queries.append(f"https://www.zomato.com/webroutes/location/search?lat={lat}&lon={lng}")
    loc_queries.append(f"https://www.zomato.com/webroutes/location/search?q={urllib.parse.quote(area or location)}")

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
                                locality_slugs.insert(0, sub_slug)
                    break
            except Exception:
                pass

    discovered_outlets = []
    seen_urls = set()

    # Step 2: Query Zomato's GPS-aware autoSuggest API
    search_terms = [f"{brand} {locality_slugs[0].replace('-', ' ')}" if locality_slugs else f"{brand} {location}", brand] if brand else [dish, get_main_category(dish)]
    for sq in [s.strip() for s in search_terms if s.strip()]:
        params = f"q={urllib.parse.quote(sq)}"
        if lat is not None and lng is not None:
            params += f"&lat={lat}&lon={lng}"
        if city_id:
            params += f"&cityId={city_id}&entityType={entity_type}&entityId={entity_id}"
        sug_raw = z_get(f"https://www.zomato.com/webroutes/search/autoSuggest?{params}", is_api=True)
        if sug_raw and sug_raw.strip().startswith("{"):
            try:
                _collect_zomato_outlets_from_json(json.loads(sug_raw), discovered_outlets, seen_urls)
            except Exception:
                pass

    # Step 3: Fetch Zomato JSON search page for this locality & city
    q_param = urllib.parse.quote(brand or dish)
    gp_urls = [f"/{city_slug}/{loc_s}-restaurants?q={q_param}" for loc_s in locality_slugs[:2]]
    gp_urls.append(f"/{city_slug}/delivery?q={q_param}")

    for gp_path in gp_urls:
        gp_raw = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(gp_path)}", is_api=True)
        if gp_raw and gp_raw.strip().startswith("{"):
            try:
                _collect_zomato_outlets_from_json(json.loads(gp_raw), discovered_outlets, seen_urls)
            except Exception:
                pass

    def url_locality_rank(url_str: str) -> int:
        slug_body = _extract_zomato_rest_slug(url_str)
        for idx_l, ls in enumerate(locality_slugs):
            if slug_body.endswith(f"-{ls}") or f"-{ls}-" in slug_body or ls in slug_body:
                return idx_l
        return 50

    def outlet_proximity_score(outlet_dict) -> tuple:
        loc_rank = url_locality_rank(outlet_dict["url"])
        gps_dist = 99.0
        if lat is not None and lng is not None and outlet_dict.get("lat") and outlet_dict.get("lng"):
            gps_dist = round(_haversine_km(lat, lng, outlet_dict["lat"], outlet_dict["lng"]), 2)
        is_far = 1 if (gps_dist != 99.0 and gps_dist > 15.0) else 0
        has_suffix_num = 1 if re.search(r"-\d+-[a-z]", outlet_dict["url"]) else 0
        return (is_far, loc_rank, has_suffix_num, gps_dist)

    def fetch_outlet_menu(store_url: str) -> dict:
        order_path = urllib.parse.urlparse(store_url).path
        raw_data = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(order_path)}", is_api=True)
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
            "meta": meta,
            "dist_km": dist_km,
        }

    # Step 4: Branded queries -> STRICT brand check + nearest outlet
    if brand:
        b_variants = _brand_slug_variants(brand)
        candidate_objs = []
        seen_c = set()

        city_slug_options = [city_slug]
        raw_loc_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")
        if raw_loc_slug and raw_loc_slug not in city_slug_options:
            city_slug_options.append(raw_loc_slug)

        for c_sl in city_slug_options[:2]:
            for bv in b_variants[:2]:
                for loc_s in locality_slugs[:3]:
                    for suffix in ("", "-1", "-2"):
                        u = f"https://www.zomato.com/{c_sl}/{bv}{suffix}-{loc_s}/order"
                        if u not in seen_c:
                            seen_c.add(u)
                            candidate_objs.append({"url": u, "name": "", "lat": None, "lng": None})

        for o in discovered_outlets:
            slug_part = _extract_zomato_rest_slug(o["url"])
            url_brand_ok = any(slug_part.startswith(bv + "-") or slug_part == bv for bv in b_variants)
            name_brand_ok = bool(o.get("name") and brands_are_same(o["name"], brand))
            if (url_brand_ok or name_brand_ok) and o["url"] not in seen_c:
                seen_c.add(o["url"])
                candidate_objs.append(o)

        candidate_objs.sort(key=outlet_proximity_score)
        ordered_urls = [c["url"] for c in candidate_objs[:8]]

        with ThreadPoolExecutor(max_workers=4) as pool:
            fetched_list = list(pool.map(fetch_outlet_menu, ordered_urls))

        valid_picks = []
        for res in fetched_list:
            store_url = res["url"]
            all_dishes = res["dishes"]
            is_blocked = res["is_blocked"]
            meta = res["meta"]
            dist_km = res["dist_km"]

            if not all_dishes:
                continue
            if dist_km != 99.0 and dist_km > 18.0:
                continue

            # Strictly verify the actual restaurant name on Zomato matches the requested brand
            actual_name = meta.get("name") or ""
            if actual_name and not brands_are_same(actual_name, brand):
                continue

            matches = [it for it in all_dishes if dish_relevance_score(it["name"], dish) > 0]
            clean_m = [m for m in matches if not is_unwanted_dish(m["name"], dish)]
            pool_m = clean_m if clean_m else matches
            if not pool_m:
                continue

            pool_m.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
            best = pool_m[0]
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
            disp_brand = f"{base_brand} ({loc_label})" if loc_label and loc_label.lower() not in base_brand.lower() else base_brand

            valid_picks.append({
                "rank": (1 if is_blocked else 0, loc_rank, round(dist_km, 1)),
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
                    "url": build_zomato_order_url(store_url, exact_name),
                },
            })

        if valid_picks:
            valid_picks.sort(key=lambda p: p["rank"])
            items.append(valid_picks[0]["item"])

    # Step 5: General nearby restaurant discovery (up to 6 nearby Zomato outlets <= 18 km)
    if not get_exclusive_owner(dish) and discovered_outlets:
        discovered_outlets.sort(key=outlet_proximity_score)
        to_check = []
        seen_rest = {canonical_brand_key(it["restaurant"]) for it in items}
        for out_obj in discovered_outlets:
            if url_locality_rank(out_obj["url"]) == 50 and out_obj.get("lat") is None:
                continue
            store_url = out_obj["url"]
            slug_part = _extract_zomato_rest_slug(store_url)
            rest_title = out_obj["name"] or clean_name(re.sub(r"-\d+$", "", slug_part).replace("-", " ").title())
            if canonical_brand_key(rest_title) in seen_rest:
                continue
            seen_rest.add(canonical_brand_key(rest_title))
            to_check.append((store_url, rest_title))
            if len(to_check) >= 6:
                break

        if to_check:
            with ThreadPoolExecutor(max_workers=4) as pool:
                fetched_gen = list(pool.map(lambda pair: (pair[1], fetch_outlet_menu(pair[0])), to_check))
            for rest_title, res in fetched_gen:
                dishes_found = res["dishes"]
                meta = res["meta"]
                dist_km = res["dist_km"]
                store_url = res["url"]

                if not dishes_found:
                    continue
                if dist_km != 99.0 and dist_km > 18.0:
                    continue
                matches = [d for d in dishes_found if dish_relevance_score(d["name"], dish) > 0 and not is_unwanted_dish(d["name"], dish)]
                if matches:
                    matches.sort(key=lambda x: dish_rank_key(x["name"], dish, x["price"]))
                    best = matches[0]
                    final_title = meta.get("name") or rest_title
                    loc_label = meta.get("locality") or ""
                    if loc_label and loc_label.lower() not in final_title.lower():
                        final_title = f"{final_title} ({loc_label})"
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
                        "url": build_zomato_order_url(store_url, best["name"]),
                    })

    return items


# ---------------- MAIN PARALLEL RUNNER ----------------
async def fetch_all_prices(dish: str, location: str, brand: str = "", lat=None, lng=None, area: str = ""):
    if lat is None or lng is None:
        return []

    swiggy_task = asyncio.to_thread(_fetch_swiggy_sync, dish, location, brand, lat, lng, area or location)
    zomato_task = asyncio.to_thread(_fetch_zomato_sync, dish, location, brand, area or location, lat, lng)

    swiggy_res, zomato_res = await asyncio.gather(swiggy_task, zomato_task)
    combined = (swiggy_res or []) + (zomato_res or [])

    print(
        f"Live HTTP results ({area or location} @ {lat},{lng}): "
        f"Swiggy={len(swiggy_res or [])}, Zomato={len(zomato_res or [])}"
    )
    return combined
