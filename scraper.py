import asyncio
import gzip
import http.cookiejar
import json
import math
import random
import re
import urllib.parse
import urllib.request

ZOMATO_CITY_IDS = {
    "mumbai": 3, "delhi": 1, "ncr": 1, "kolkata": 2,
    "bangalore": 4, "bengaluru": 4, "pune": 5,
    "hyderabad": 6, "chennai": 7, "jaipur": 10,
    "ahmedabad": 11, "indore": 14, "surat": 38,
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
    return f"{base}#:~:text={urllib.parse.quote(phrase)}"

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

# ---------------- 1. SWIGGY HTTP ENGINE ----------------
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
                    sla = rest_info.get("sla") if isinstance(rest_info.get("sla"), dict) else {}
                    travel_km = sla.get("lastMileTravel") or 0
                    if isinstance(travel_km, (int, float)) and travel_km > 15:
                        return
                    if rest_info.get("availability", {}).get("opened") is False:
                        return

                    lat_long = rest_info.get("latLong") or ""
                    if user_lat and user_lng and "," in str(lat_long):
                        try:
                            rlat, rlng = [float(x.strip()) for x in str(lat_long).split(",")[:2]]
                            if _haversine_km(user_lat, user_lng, rlat, rlng) > 20:
                                return
                        except Exception:
                            pass

                    dish_clean = clean_name(info.get("name"))
                    candidates.append({
                        "dish_name": dish_clean,
                        "restaurant": clean_name(rest_info.get("name", "Swiggy Restaurant")),
                        "base_price": price,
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
            if brand_matches(c["restaurant"], brand) and dish_relevance_score(c["dish_name"], dish) >= 1
        ]
        if not brand_pool:
            brand_pool = [c for c in candidates if brand_matches(c["restaurant"], brand) and dish_relevance_score(c["dish_name"], dish) >= 1]

        if brand_pool:
            brand_pool.sort(key=lambda x: (-dish_relevance_score(x["dish_name"], dish), x["base_price"]))
            best_b = brand_pool[0]
            seen_brands.add(norm_brand(best_b["restaurant"]))
            selected.append(best_b)

    q_words = [w for w in re.sub(r"[^a-z0-9\s]", "", dish.lower()).split() if len(w) > 2 and w != "and"]
    min_score = len(q_words) if len(q_words) <= 2 else max(2, len(q_words) - 1)
    strict_pool = [c for c in clean_pool if dish_relevance_score(c["dish_name"], dish) >= min_score]
    other_pool = strict_pool if strict_pool else [c for c in clean_pool if dish_relevance_score(c["dish_name"], dish) >= 1]
    if not other_pool:
        other_pool = clean_pool

    other_pool.sort(key=lambda x: (-dish_relevance_score(x["dish_name"], dish), x["base_price"]))

    for c in other_pool:
        r_key = norm_brand(c["restaurant"])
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

# ---------------- 2. ZOMATO DIRECT WEBROUTES + BING DISCOVERY ----------------
def _collect_zomato_urls_from_json(obj, brand_parts, found):
    if isinstance(obj, dict):
        for k in ("orderUrl", "resUrl", "url", "clickUrl", "pageUrl"):
            val = obj.get(k)
            if isinstance(val, str) and "/" in val:
                low = val.lower()
                if all(p in low for p in brand_parts) and "/delivery" not in low and "/restaurants" not in low:
                    clean = val if val.startswith("http") else f"https://www.zomato.com{val}"
                    clean = clean.split("?")[0].split("#")[0].rstrip("/")
                    clean = re.sub(r"/(info|book|menu|reviews|photos|order)$", "", clean) + "/order"
                    if clean not in found:
                        found.append(clean)
        for v in obj.values():
            _collect_zomato_urls_from_json(v, brand_parts, found)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_urls_from_json(it, brand_parts, found)

def _discover_zomato_store_urls_bing(brand: str, area: str, city: str) -> list:
    """Fast Bing search fallback for exact Zomato restaurant /order URL (works cleanly on Render IPs)."""
    city_slug = re.sub(r"[^a-z0-9]+", "-", (city or "").lower().strip()).strip("-")
    brand_words = [w for w in re.sub(r"[^a-z0-9\s]", "", brand.lower()).split() if len(w) > 1]
    area_words = [w for w in re.sub(r"[^a-z0-9\s]", "", area.lower()).split() if len(w) > 2]

    queries = [
        f'site:zomato.com/{city_slug} "{brand}" "{area}"',
        f'site:zomato.com/{city_slug} "{brand}" {city}',
    ]
    found = []
    for q in queries:
        try:
            url = f"https://www.bing.com/search?q={urllib.parse.quote(q)}&count=8"
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": BROWSER_UA,
                    "Accept": "text/html,application/xhtml+xml",
                    "Accept-Encoding": "gzip",
                    "Accept-Language": "en-IN,en;q=0.9",
                },
            )
            with urllib.request.urlopen(req, timeout=5) as resp:
                html_text = _read_resp_text(resp)

            matches = re.findall(
                r"https?://(?:www\.)?zomato\.com/([a-z0-9\-]+/[a-z0-9\-]+)(?:/(?:order|info|menu))?",
                html_text,
                flags=re.I,
            )
            scored = []
            for path in matches:
                low = path.lower()
                if any(bad in low for bad in ["/delivery", "/restaurants", "/ncr/"]):
                    continue
                if city_slug and not low.startswith(f"{city_slug}/"):
                    continue
                if all(bw in low for bw in brand_words[:2]):
                    score = sum(1 for aw in area_words if aw in low)
                    full = f"https://www.zomato.com/{path}/order"
                    if full not in [u for _, u in scored]:
                        scored.append((score, full))
            if scored:
                scored.sort(key=lambda x: -x[0])
                found.extend([u for _, u in scored[:3]])
                break
        except Exception as e:
            print("Zomato Bing discovery warning:", e)
    return found

def _extract_zomato_menu_from_html_or_json(text: str) -> list:
    dishes = []
    seen = set()

    # 1. JSON dish objects inside Zomato getPage / __PRELOADED_STATE__
    for m in re.finditer(r'"name"\s*:\s*"([^"]{3,85})"\s*,\s*"[^"]*"\s*:\s*[^,]+,\s*"(?:price|min_price|default_price|display_price)"\s*:\s*"?(?:₹\s*)?(\d+(?:\.\d+)?)"?', text):
        name = clean_name(m.group(1))
        price = float(m.group(2))
        if 25 <= price <= 2500 and name not in seen:
            seen.add(name)
            dishes.append({"name": name, "price": price})

    # 2. HTML <h3>Dish Name</h3> ... ₹Price blocks
    for m in re.finditer(r"<h3[^>]*>(.*?)</h3>(.{0,600})", text, flags=re.S | re.I):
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

def _fetch_zomato_sync(dish: str, location: str, brand: str, area: str):
    items = []
    opener = _make_opener()
    city_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")
    city_id = ZOMATO_CITY_IDS.get(city_slug)
    area_tokens = [w for w in re.sub(r"[^a-z0-9\s]", "", f"{area} {location}".lower()).split() if len(w) > 2]

    def z_get(url: str, is_api: bool = False) -> str:
        headers = {
            "User-Agent": BROWSER_UA,
            "Accept": "application/json, text/plain, */*" if is_api else "text/html,application/xhtml+xml,*/*",
            "Accept-Encoding": "gzip",
            "Accept-Language": "en-IN,en;q=0.9",
            "Referer": f"https://www.zomato.com/{city_slug}/delivery" if city_slug else "https://www.zomato.com/",
        }
        if is_api:
            headers["x-requested-with"] = "XMLHttpRequest"
        req = urllib.request.Request(url, headers=headers)
        try:
            with opener.open(req, timeout=6) as resp:
                return _read_resp_text(resp)
        except Exception as e:
            print(f"Zomato HTTP warning ({url[:65]}):", e)
            return ""

    # Warm session cookie on Zomato city page
    if city_slug:
        z_get(f"https://www.zomato.com/{city_slug}/delivery")

    if brand:
        brand_parts = [w for w in re.sub(r"[^a-z0-9\s]", "", brand.lower()).split() if len(w) > 1]
        core_parts = [w for w in brand_parts if w not in GENERIC_FOOD_WORDS] or brand_parts[:1]
        store_urls = []

        # Step A: Zomato's own autoSuggest API
        for sq in [f"{brand} {area}", brand]:
            params = f"q={urllib.parse.quote(sq)}"
            if city_id:
                params += f"&cityId={city_id}&entityType=city&entityId={city_id}"
            raw_sug = z_get(f"https://www.zomato.com/webroutes/search/autoSuggest?{params}", is_api=True)
            if raw_sug and raw_sug.strip().startswith("{"):
                try:
                    sug_json = json.loads(raw_sug)
                    _collect_zomato_urls_from_json(sug_json, brand_parts, store_urls)
                    if not store_urls:
                        _collect_zomato_urls_from_json(sug_json, core_parts, store_urls)
                except Exception:
                    pass
            if store_urls:
                break

        # Step B: Bing search discovery if autoSuggest returned empty
        if not store_urls:
            store_urls = _discover_zomato_store_urls_bing(brand, area, location)

        # Prioritize store URL matching local area tokens (e.g. charni-road / girgaon)
        if store_urls:
            store_urls.sort(key=lambda u: -sum(1 for tok in area_tokens if tok in u.lower()))

        for store_url in store_urls[:2]:
            order_path = store_url.replace("https://www.zomato.com", "")
            raw_json = z_get(f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(order_path)}", is_api=True)
            all_dishes = _extract_zomato_menu_from_html_or_json(raw_json) if raw_json else []

            if not all_dishes:
                raw_html = z_get(store_url, is_api=False)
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
                    items.append({
                        "app": "Zomato",
                        "restaurant": brand.title(),
                        "dish_name": exact_name,
                        "base_price": best["price"],
                        "delivery_fee": 40,
                        "packaging_fee": 20,
                        "platform_fee": 10,
                        "discount": 0,
                        "url": build_zomato_order_url(store_url, exact_name),
                    })
                    break

    # General Zomato discovery when no brand specified (or non-exclusive dish)
    if not get_exclusive_owner(dish) and not items and city_slug in ZOMATO_CITY_IDS:
        main_cat = get_main_category(dish)
        store_urls = _discover_zomato_store_urls_bing(main_cat, area, location)
        seen_rest = set()
        for store_url in store_urls[:3]:
            slug_part = store_url.replace("https://www.zomato.com/", "").split("/")[1]
            rest_title = clean_name(re.sub(r"-\d+$", "", slug_part).replace("-", " ").title())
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
    zomato_task = asyncio.to_thread(_fetch_zomato_sync, dish, location, brand, area or location)

    swiggy_res, zomato_res = await asyncio.gather(swiggy_task, zomato_task)
    combined = (swiggy_res or []) + (zomato_res or [])

    print(
        f"Live HTTP results ({area or location} @ {lat},{lng}): "
        f"Swiggy={len(swiggy_res or [])}, Zomato={len(zomato_res or [])}"
    )
    return combined
