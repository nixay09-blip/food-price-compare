import asyncio
import gzip
import http.cookiejar
import json
import math
import random
import re
import urllib.parse
import urllib.request
from curl_cffi import requests as curl_requests

ZOMATO_CITY_IDS = {
    "mumbai": 3, "delhi": 1, "ncr": 1, "kolkata": 2,
    "bangalore": 4, "bengaluru": 4, "pune": 5,
    "hyderabad": 6, "chennai": 7, "jaipur": 10,
    "ahmedabad": 11, "indore": 14, "surat": 38,
}

NEIGHBORHOOD_HINTS = {
    "dahanu": ["dahanu-locality", "dahanu-city", "malyan"],
    "palghar": ["palghar", "mahim-road", "vevoor"],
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
    "bucket", "box", "thali", "2 pcs", "2x", "buy 1", "platter"
]

NON_VEG_WORDS = ["chicken", "mutton", "egg", "fish", "prawn", "meat", "keema", "pepperoni", "sausage", "non-veg"]

GENERIC_FOOD_WORDS = {
    "pizza", "pizzas", "burger", "burgers", "biryani", "cafe",
    "kitchen", "restaurant", "express", "india", "pure", "veg", "foods", "food"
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

CATEGORY_RULES = {
    "burger": {
        "allow": ["burger", "american", "fries", "wendy", "mcdonald", "kfc"],
        "block": ["misal", "lunch home", "biryani", "maharashtrian", "marathi", "south indian", "udupi", "thali", "sweets", "mithai", "chinese", "pizza"]
    },
    "pizza": {
        "allow": ["pizza", "pizzeria", "italian", "domino", "oven"],
        "block": ["mcdonald", "burger", "sandwich", "sando", "misal", "lunch home", "biryani", "maharashtrian", "south indian", "udupi", "thali", "sweets"]
    },
    "biryani": {
        "allow": ["biryani", "mughlai", "hyderabadi", "awadhi", "kebab", "lucknowi"],
        "block": ["pizza", "burger", "waffle", "ice cream", "bakery", "cafe", "sandwich"]
    },
    "dosa": {
        "allow": ["south indian", "dosa", "udupi", "idli", "tiffin"],
        "block": ["pizza", "burger", "chinese", "bakery"]
    },
    "momo": {
        "allow": ["momo", "tibetan", "chinese", "asian"],
        "block": ["south indian", "misal", "lunch home", "biryani", "sweets", "pizza"]
    },
    "cake": {
        "allow": ["bakery", "dessert", "cake", "pastry", "sweet"],
        "block": ["biryani", "lunch home", "misal", "chinese", "pizza", "burger"]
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

def norm_brand(text: str) -> str:
    s = re.sub(r"[^a-z0-9\s]", "", (text or "").lower())
    for word in ["restaurant", "cafe", "kitchen", "india", "pure veg"]:
        s = re.sub(rf"\b{word}\b", "", s)
    return " ".join(s.split())

def get_exclusive_owner(dish_name: str) -> str:
    low = (dish_name or "").lower()
    for kw, owner in EXCLUSIVE_DISH_BRANDS.items():
        if kw in low:
            return owner
    return ""

def brand_matches(restaurant_name: str, target_brand: str) -> bool:
    if not target_brand:
        return False
    r = norm_brand(restaurant_name)
    t = norm_brand(target_brand)
    if not r or not t:
        return False
    if t in r:
        return True
    t_core = [w for w in t.split() if w not in GENERIC_FOOD_WORDS and len(w) > 2]
    if not t_core:
        return r == t
    if len(t.split()) >= 2 and t.split()[0] in GENERIC_FOOD_WORDS:
        return all(w in r for w in t.split())
    return all(w in r or (w.endswith("s") and w[:-1] in r) for w in t_core)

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
    if main_cat == "pizza" and any(w in d for w in ["sandwich", "burger", "pasta", "roll", "wrap", "toast"]):
        return True
    if main_cat == "burger" and any(w in d for w in ["pizza", "sandwich", "biryani", "pasta"]):
        return True

    for kw in ADDON_KEYWORDS:
        if kw in d and kw not in q:
            return True
    if "double" in d and "double" not in q:
        return True
    if "cheese" in d and "cheese" not in q and len(d) > len(q) + 15:
        return True

    return False

def dish_relevance_score(dish_name: str, user_query: str) -> int:
    d = dish_name.lower()
    q_words = [w for w in re.sub(r"[^a-z0-9\s]", "", user_query.lower()).split() if len(w) > 2 and w != "and"]
    if not q_words:
        return 1
    return sum(1 for w in q_words if w in d)

def build_zomato_order_url(raw_url: str, dish_name: str) -> str:
    clean_u = (raw_url or "").split("?")[0].split("#")[0].rstrip("/")
    clean_u = re.sub(r"/(info|book|menu|reviews|photos|order)$", "", clean_u)
    if clean_u:
        clean_u = f"{clean_u}/order"
    return append_text_highlight(clean_u, dish_name)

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

# ---------------- 1. SWIGGY DELIVERABLE & NEAREST OUTLET ENGINE ----------------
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

                    if rest_info.get("availability", {}).get("opened") is False:
                        return
                    if rest_info.get("unserviceable") is True:
                        return

                    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
                    serviceability = str(sla.get("serviceability") or "").upper()
                    if serviceability and serviceability != "SERVICEABLE":
                        return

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

                    if dist_km > 15 and dist_km != 99.0:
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
                        "url": build_swiggy_direct_url(rest_info, dish_clean, raw_city_slug)
                    })
                    return

        for v in obj.values():
            extract_swiggy_candidates(v, candidates, raw_city_slug, user_lat, user_lng, current_rest)
    elif isinstance(obj, list):
        for item in obj:
            extract_swiggy_candidates(item, candidates, raw_city_slug, user_lat, user_lng, current_rest)

def pick_swiggy_items(candidates: list, dish: str, brand: str = "", limit: int = 6):
    clean_pool = [c for c in candidates if not is_unwanted_dish(c["dish_name"], dish)]
    if not clean_pool:
        clean_pool = candidates

    selected = []
    seen_brands = set()

    if brand.strip():
        brand_pool = [
            c for c in clean_pool
            if brand_matches(c.get("raw_restaurant", c["restaurant"]), brand) and dish_relevance_score(c["dish_name"], dish) >= 1
        ]
        if not brand_pool:
            brand_pool = [
                c for c in candidates
                if brand_matches(c.get("raw_restaurant", c["restaurant"]), brand) and dish_relevance_score(c["dish_name"], dish) >= 1
            ]

        if brand_pool:
            brand_pool.sort(key=lambda x: (round(x.get("distance_km", 99.0), 1), -dish_relevance_score(x["dish_name"], dish), x["base_price"]))
            best_b = brand_pool[0]
            seen_brands.add(norm_brand(best_b.get("raw_restaurant", best_b["restaurant"])))
            selected.append(best_b)

    q_words = [w for w in re.sub(r"[^a-z0-9\s]", "", dish.lower()).split() if len(w) > 2 and w != "and"]
    min_score = len(q_words) if len(q_words) <= 2 else max(2, len(q_words) - 1)
    strict_pool = [c for c in clean_pool if dish_relevance_score(c["dish_name"], dish) >= min_score]
    other_pool = strict_pool if strict_pool else [c for c in clean_pool if dish_relevance_score(c["dish_name"], dish) >= 1]
    if not other_pool:
        other_pool = clean_pool

    other_pool.sort(key=lambda x: (-dish_relevance_score(x["dish_name"], dish), round(x.get("distance_km", 99.0), 1), x["base_price"]))

    for c in other_pool:
        r_key = norm_brand(c.get("raw_restaurant", c["restaurant"]))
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
            "url": item["url"]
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
        "showUserDefaultAddressHint": False
    }))
    opener = _make_opener({
        ".swiggy.com": {
            "userLocation": loc_cookie,
            "_guest_tid": str(random.randint(10000000, 99999999)),
        }
    })

    def call_api(query: str):
        encoded = urllib.parse.quote(query)
        api_url = (
            f"https://www.swiggy.com/dapi/restaurants/search/v3"
            f"?lat={lat}&lng={lng}&str={encoded}&trackingId=null"
            f"&submitAction=ENTER&queryUniqueId={random.randint(100000,999999)}&selectedPLTab=DISH"
        )
        req = urllib.request.Request(
            api_url,
            headers={
                "User-Agent": BROWSER_UA,
                "Accept": "application/json, text/plain, */*",
                "Accept-Encoding": "gzip",
                "Referer": "https://www.swiggy.com/search",
                "x-requested-with": "XMLHttpRequest",
            },
        )
        try:
            with opener.open(req, timeout=7) as resp:
                raw = _read_resp_text(resp)
                if raw.strip().startswith("{"):
                    return json.loads(raw)
        except Exception as e:
            print(f"Swiggy HTTP warning ({query}):", e)
        return None

    def add_items(items):
        for it in items:
            key = (it["app"], norm_brand(it["restaurant"]), it["dish_name"].lower())
            if key not in seen_keys:
                seen_keys.add(key)
                results.append(it)

    if brand:
        data_b = call_api(get_short_brand_query(brand, dish))
        if data_b and not is_swiggy_unserviceable(data_b):
            cand_b = []
            extract_swiggy_candidates(data_b, cand_b, raw_city_slug, lat, lng)
            add_items(pick_swiggy_items(cand_b, dish, brand=brand, limit=3))

    data_g = call_api(dish)
    if data_g and not is_swiggy_unserviceable(data_g):
        cand_g = []
        extract_swiggy_candidates(data_g, cand_g, raw_city_slug, lat, lng)
        add_items(pick_swiggy_items(cand_g, dish, brand=brand, limit=6))

    return results

# ---------------- 2. ZOMATO NEAREST OUTLET ENGINE ----------------
def _expand_locality_slugs(area: str) -> list:
    low = (area or "").lower()
    slugs = []
    for key, hints in NEIGHBORHOOD_HINTS.items():
        if key in low:
            for h in hints:
                if h not in slugs:
                    slugs.append(h)
    clean_s = re.sub(r"[^a-z0-9]+", "-", low).strip("-")
    if clean_s and clean_s not in slugs:
        slugs.append(clean_s)
    for w in clean_s.split("-"):
        if len(w) > 3 and w not in slugs:
            slugs.append(w)
    return slugs

def _brand_slug_variants(brand: str) -> list:
    raw = re.sub(r"[^a-z0-9\s]", "", (brand or "").lower()).strip()
    s1 = re.sub(r"\s+", "-", raw)
    variants = [s1] if s1 else []
    no_generic = re.sub(r"-(pizza|burgers|burger|biryani|coffee)$", "", s1)
    if no_generic and no_generic not in variants:
        variants.append(no_generic)
    return variants

def _walk_zomato_json(obj, dishes: list, seen: set):
    if isinstance(obj, dict):
        name = obj.get("name")
        raw_price = obj.get("price") or obj.get("min_price") or obj.get("display_price") or obj.get("default_price")
        if isinstance(name, str) and raw_price is not None and not obj.get("cuisines") and not obj.get("resId"):
            m = re.search(r"(\d+(?:\.\d+)?)", str(raw_price))
            if m:
                price = float(m.group(1))
                cleaned = clean_name(name)
                if 25 <= price <= 2500 and len(cleaned) >= 3 and cleaned not in seen:
                    seen.add(cleaned)
                    dishes.append({"name": cleaned, "price": price})
                    return
        for v in obj.values():
            _walk_zomato_json(v, dishes, seen)
    elif isinstance(obj, list):
        for it in obj:
            _walk_zomato_json(it, dishes, seen)

def _collect_zomato_outlets_from_json(obj, city_slug: str, out_list: list, seen_urls: set):
    if isinstance(obj, dict):
        res_url = obj.get("orderUrl") or obj.get("resUrl") or obj.get("url") or obj.get("clickUrl") or obj.get("pageUrl") or ""
        if isinstance(res_url, str) and f"/{city_slug}/" in res_url.lower():
            low = res_url.lower()
            if not any(bad in low for bad in ["/delivery", "/restaurants", "/dine-out", "/nightlife", "/collection"]):
                clean = res_url if res_url.startswith("http") else f"https://www.zomato.com{res_url}"
                clean = clean.split("?")[0].split("#")[0].rstrip("/")
                clean = re.sub(r"/(info|book|menu|reviews|photos|order)$", "", clean) + "/order"
                if clean not in seen_urls:
                    seen_urls.add(clean)
                    lat_v = obj.get("latitude") or obj.get("lat")
                    lng_v = obj.get("longitude") or obj.get("lng") or obj.get("lon")
                    out_list.append({
                        "url": clean,
                        "name": clean_name(obj.get("name") or obj.get("title") or ""),
                        "lat": float(lat_v) if lat_v else None,
                        "lng": float(lng_v) if lng_v else None,
                    })
        for v in obj.values():
            _collect_zomato_outlets_from_json(v, city_slug, out_list, seen_urls)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_outlets_from_json(it, city_slug, out_list, seen_urls)

def _extract_zomato_menu_from_html_or_json(text: str) -> list:
    dishes = []
    seen = set()
    if not text:
        return dishes

    stripped = text.strip()
    if stripped.startswith("{"):
        try:
            _walk_zomato_json(json.loads(stripped), dishes, seen)
            if dishes:
                return dishes
        except Exception:
            pass

    m_state = re.search(r"window\.__PRELOADED_STATE__\s*=\s*JSON\.parse\(\"(.+?)\"\);", text)
    if m_state:
        try:
            unescaped = bytes(m_state.group(1), "utf-8").decode("unicode_escape")
            _walk_zomato_json(json.loads(unescaped), dishes, seen)
            if dishes:
                return dishes
        except Exception:
            pass

    for m in re.finditer(r"<h3[^>]*>(.*?)</h3>(.{0,650})", text, flags=re.S | re.I):
        raw_name = re.sub(r"<[^>]+>", " ", m.group(1))
        name = clean_name(raw_name)
        if not name or len(name) < 3 or len(name) > 90 or name in seen:
            continue
        snippet = re.sub(r"<[^>]+>", " ", m.group(2))
        pm = re.search(r"(?:₹|Rs\.?)\s*(\d+(?:\.\d+)?)(?!\s*(?:off|cashback|save|discount))", snippet, flags=re.I)
        if pm:
            price = float(pm.group(1))
            if 25 <= price <= 2500:
                seen.add(name)
                dishes.append({"name": name, "price": price})

    return dishes

def _fetch_zomato_sync(dish: str, location: str, brand: str, area: str, lat: float = None, lng: float = None):
    items = []
    city_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")
    if not city_slug:
        return items

    locality_slugs = _expand_locality_slugs(area)
    session = curl_requests.Session(impersonate="chrome")

    # Inject user's exact GPS coordinates into Zomato cookies so server-side checks resolve delivery
    if lat is not None and lng is not None:
        session.cookies.set("lat", str(lat), domain=".zomato.com", path="/")
        session.cookies.set("lon", str(lng), domain=".zomato.com", path="/")
        zloc_payload = urllib.parse.quote(json.dumps({
            "lat": lat,
            "lon": lng,
            "address": area or location,
            "city_name": location,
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
            r = session.get(url, headers=headers, timeout=7)
            if r.status_code != 200:
                return ""
            return r.text
        except Exception:
            return ""

    z_get(f"https://www.zomato.com/{city_slug}/delivery", is_api=False)

    # Step 1: Resolve Zomato exact GPS location context
    city_id = ZOMATO_CITY_IDS.get(city_slug)
    entity_id = city_id
    entity_type = "city"
    if lat is not None and lng is not None:
        loc_raw = z_get(f"https://www.zomato.com/webroutes/location/search?lat={lat}&lon={lng}", is_api=True)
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
                        if len(parts) >= 2 and parts[1] not in ("delivery", "restaurants"):
                            sub_slug = parts[1].replace("-restaurants", "")
                            if sub_slug and sub_slug not in locality_slugs:
                                locality_slugs.insert(0, sub_slug)
            except Exception:
                pass

    discovered_outlets = []
    seen_urls = set()

    # Step 2: Query Zomato's GPS-aware autoSuggest API
    search_terms = [brand, f"{brand} {area}"] if brand else [dish, get_main_category(dish)]
    for sq in [s.strip() for s in search_terms if s.strip()]:
        params = f"q={urllib.parse.quote(sq)}"
        if lat is not None and lng is not None:
            params += f"&lat={lat}&lon={lng}"
        if city_id:
            params += f"&cityId={city_id}&entityType={entity_type}&entityId={entity_id}"
        sug_raw = z_get(f"https://www.zomato.com/webroutes/search/autoSuggest?{params}", is_api=True)
        if sug_raw and sug_raw.strip().startswith("{"):
            try:
                _collect_zomato_outlets_from_json(json.loads(sug_raw), city_slug, discovered_outlets, seen_urls)
            except Exception:
                pass
        if discovered_outlets:
            break

    # Step 3: Fetch Zomato JSON search page
    q_param = urllib.parse.quote(brand or dish)
    gp_search = z_get(
        f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(f'/{city_slug}/delivery?q={q_param}')}",
        is_api=True,
    )
    if gp_search and gp_search.strip().startswith("{"):
        try:
            _collect_zomato_outlets_from_json(json.loads(gp_search), city_slug, discovered_outlets, seen_urls)
        except Exception:
            pass

    for loc_s in locality_slugs[:2]:
        gp_loc = z_get(
            f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(f'/{city_slug}/{loc_s}-restaurants?q={q_param}')}",
            is_api=True,
        )
        if gp_loc and gp_loc.strip().startswith("{"):
            try:
                _collect_zomato_outlets_from_json(json.loads(gp_loc), city_slug, discovered_outlets, seen_urls)
            except Exception:
                pass

    def outlet_proximity_score(outlet_dict) -> tuple:
        u = outlet_dict["url"].lower()
        gps_dist = 99.0
        if lat is not None and lng is not None and outlet_dict.get("lat") and outlet_dict.get("lng"):
            gps_dist = round(_haversine_km(lat, lng, outlet_dict["lat"], outlet_dict["lng"]), 2)
        loc_rank = 50
        for idx_l, ls in enumerate(locality_slugs):
            if ls in u:
                loc_rank = idx_l
                break
        return (gps_dist, loc_rank)

    # Step 4: Branded queries -> 2-pass check (deliverable first, fallback to nearest locality outlet)
    if brand:
        b_variants = _brand_slug_variants(brand)
        brand_outlets = [o for o in discovered_outlets if any(bv in o["url"].lower() for bv in b_variants)]
        brand_outlets.sort(key=outlet_proximity_score)

        probe_urls = []
        for bv in b_variants[:2]:
            for loc_s in locality_slugs[:4]:
                for suffix in ("", "-1", "-2", "-3"):
                    u = f"https://www.zomato.com/{city_slug}/{bv}{suffix}-{loc_s}/order"
                    if u not in seen_urls:
                        seen_urls.add(u)
                        probe_urls.append(u)

        ordered_urls = [o["url"] for o in brand_outlets] + probe_urls
        fallback_menu_candidate = None

        for store_url in ordered_urls[:8]:
            order_path = store_url.replace("https://www.zomato.com", "")
            raw_data = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(order_path)}", is_api=True)
            is_blocked_msg = bool(raw_data and "does not deliver" in raw_data.lower())

            all_dishes = _extract_zomato_menu_from_html_or_json(raw_data) if raw_data else []
            if not all_dishes:
                raw_html = z_get(store_url, is_api=False)
                if raw_html and "does not deliver" in raw_html.lower():
                    is_blocked_msg = True
                all_dishes = _extract_zomato_menu_from_html_or_json(raw_html) if raw_html else []

            if all_dishes:
                matches = [
                    {**it, "score": dish_relevance_score(it["name"], dish)}
                    for it in all_dishes
                    if dish_relevance_score(it["name"], dish) > 0
                ]
                clean_m = [m for m in matches if not is_unwanted_dish(m["name"], dish)]
                pool = clean_m if clean_m else matches
                if pool:
                    pool.sort(key=lambda x: (-x["score"], x["price"]))
                    best = pool[0]
                    exact_name = clean_name(best["name"])
                    slug_body = store_url.replace("https://www.zomato.com/", "").split("/")[1]
                    loc_label = ""
                    for ls in locality_slugs:
                        if ls in slug_body:
                            loc_label = ls.replace("-", " ").title()
                            break
                    disp_brand = f"{brand.title()} ({loc_label})" if loc_label else brand.title()
                    built_item = {
                        "app": "Zomato",
                        "restaurant": disp_brand,
                        "dish_name": exact_name,
                        "base_price": best["price"],
                        "delivery_fee": 40,
                        "packaging_fee": 20,
                        "platform_fee": 10,
                        "discount": 0,
                        "url": build_zomato_order_url(store_url, exact_name),
                    }
                    if not is_blocked_msg:
                        items.append(built_item)
                        break
                    elif fallback_menu_candidate is None:
                        fallback_menu_candidate = built_item

        if not items and fallback_menu_candidate is not None:
            items.append(fallback_menu_candidate)

    # Step 5: General restaurant discovery when no brand specified
    if not get_exclusive_owner(dish) and not items and discovered_outlets:
        discovered_outlets.sort(key=outlet_proximity_score)
        seen_rest = set()
        for out_obj in discovered_outlets[:5]:
            store_url = out_obj["url"]
            slug_part = store_url.replace("https://www.zomato.com/", "").split("/")[1]
            rest_title = out_obj["name"] or clean_name(re.sub(r"-\d+$", "", slug_part).replace("-", " ").title())
            if rest_title.lower() in seen_rest:
                continue
            seen_rest.add(rest_title.lower())
            order_path = store_url.replace("https://www.zomato.com", "")
            raw_data = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(order_path)}", is_api=True)
            if not raw_data:
                raw_data = z_get(store_url, is_api=False)
            dishes_found = _extract_zomato_menu_from_html_or_json(raw_data) if raw_data else []
            matches = [d for d in dishes_found if dish_relevance_score(d["name"], dish) > 0]
            if matches:
                matches.sort(key=lambda x: x["price"])
                best = matches[0]
                items.append({
                    "app": "Zomato",
                    "restaurant": rest_title,
                    "dish_name": best["name"],
                    "base_price": best["price"],
                    "delivery_fee": 40,
                    "packaging_fee": 20,
                    "platform_fee": 10,
                    "discount": 0,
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
