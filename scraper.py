import asyncio
import json
import math
import os
import random
import re
import sys
import urllib.parse
import urllib.request
import nodriver as uc

ZOMATO_CITY_IDS = {
    "mumbai": 3, "delhi": 1, "ncr": 1, "kolkata": 2,
    "bangalore": 4, "bengaluru": 4, "pune": 5,
    "hyderabad": 6, "chennai": 7, "jaipur": 10,
    "ahmedabad": 11, "indore": 14, "surat": 38,
}

PROFILE_DIR = os.path.abspath("chrome_profile")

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
    # Use exact dish name first (without stripping parentheses) so browser text-fragment matches exact H3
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

# ---------------- 1. SWIGGY ----------------
def is_swiggy_unserviceable(data: dict) -> bool:
    if not isinstance(data, dict):
        return True
    raw_dump = json.dumps(data).lower()
    if "location_unserviceable" in raw_dump or "swiggy_not_present" in raw_dump or "not present at this location" in raw_dump:
        return True
    return False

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

async def _set_swiggy_location_cookies(page, lat: float, lng: float, area: str):
    loc_payload = json.dumps({
        "lat": lat,
        "lng": lng,
        "address": area or "India",
        "area": area or "",
        "showUserDefaultAddressHint": False
    })
    encoded_loc = urllib.parse.quote(loc_payload)
    js = f"""
    (() => {{
        document.cookie = "userLocation={encoded_loc}; path=/; domain=.swiggy.com; max-age=86400";
        document.cookie = "_guest_tid={random.randint(10000000, 99999999)}; path=/; domain=.swiggy.com; max-age=86400";
    }})()
    """
    try:
        await page.evaluate(js)
    except Exception as e:
        print("Swiggy cookie set warning:", e)

async def _fetch_swiggy_api(browser, page, lat, lng, query):
    encoded = urllib.parse.quote(query)
    api_url = (
        f"https://www.swiggy.com/dapi/restaurants/search/v3"
        f"?lat={lat}&lng={lng}&str={encoded}&trackingId=null"
        f"&submitAction=ENTER&queryUniqueId={random.randint(100000,999999)}&selectedPLTab=DISH"
    )
    js = f"""
    (async () => {{
        const r = await fetch("{api_url}", {{
            credentials: "include",
            headers: {{
                "accept": "application/json, text/plain, */*",
                "x-requested-with": "XMLHttpRequest"
            }}
        }});
        if (!r.ok) return "";
        return await r.text();
    }})()
    """
    for attempt in range(3):
        try:
            active_page = browser.main_tab or page
            raw = await active_page.evaluate(js, await_promise=True)
            if raw and raw.strip().startswith("{"):
                return json.loads(raw)
        except Exception as e:
            print(f"Swiggy retry {attempt + 1} ({query}):", e)
        await asyncio.sleep(1.5)
    return None

# ---------------- 2. ZOMATO ----------------
def _discover_zomato_store_url_sync(brand: str, area: str, city: str) -> str:
    """Fallback web discovery for exact Zomato restaurant /order URL in the user's area."""
    city_slug = re.sub(r"[^a-z0-9]+", "-", (city or "").lower().strip()).strip("-")
    brand_slug_words = [w for w in re.sub(r"[^a-z0-9\s]", "", brand.lower()).split() if len(w) > 1]
    area_words = [w for w in re.sub(r"[^a-z0-9\s]", "", area.lower()).split() if len(w) > 2]

    queries = [
        f'site:zomato.com/{city_slug} "{brand}" "{area}"',
        f'site:zomato.com/{city_slug} "{brand}" {city}',
    ]
    for q in queries:
        try:
            url = f"https://html.duckduckgo.com/html/?q={urllib.parse.quote(q)}"
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
                    "Accept": "text/html",
                },
            )
            with urllib.request.urlopen(req, timeout=6) as resp:
                html_text = resp.read().decode("utf-8", errors="ignore")

            matches = re.findall(r"https?://(?:www\.)?zomato\.com/([a-z0-9\-]+/[a-z0-9\-]+)(?:/(?:order|info|menu))?", html_text, flags=re.I)
            candidates = []
            for path in matches:
                low = path.lower()
                if any(bad in low for bad in ["/delivery", "/restaurants", "/ncr/"]):
                    continue
                if city_slug and not low.startswith(f"{city_slug}/"):
                    continue
                if all(bw in low for bw in brand_slug_words[:2]):
                    score = sum(1 for aw in area_words if aw in low)
                    candidates.append((score, f"https://www.zomato.com/{path}/order"))

            if candidates:
                candidates.sort(key=lambda x: -x[0])
                return candidates[0][1]
        except Exception as e:
            print("Zomato URL discovery fallback warning:", e)
    return ""

async def _resolve_zomato_location(page, area: str, location: str):
    area_tokens = [w for w in re.sub(r"[^a-z0-9\s]", "", f"{area} {location}".lower()).split() if len(w) > 2]
    city_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")

    for query in [area, location]:
        if not query:
            continue
        try:
            loc_api = f"https://www.zomato.com/webroutes/location/search?q={urllib.parse.quote(query)}"
            raw = await page.evaluate(
                f"""(async () => {{
                    const r = await fetch("{loc_api}", {{
                        credentials: "include",
                        headers: {{ "accept": "application/json", "x-requested-with": "XMLHttpRequest" }}
                    }});
                    return r.ok ? await r.text() : "";
                }})()""",
                await_promise=True,
            )
            data = json.loads(raw) if raw and raw.strip().startswith("{") else {}
            suggestions = data.get("locationSuggestions") or data.get("suggestions") or []
            for best in suggestions[:4]:
                title = (best.get("title") or best.get("name") or "").lower()
                city_name = (best.get("city_name") or "").lower()
                raw_url = (best.get("order_url") or best.get("url") or "").lower()
                combined = f"{title} {city_name} {raw_url}"

                if not any(tok in combined for tok in area_tokens):
                    continue

                city_id = best.get("city_id") or best.get("cityId")
                entity_id = best.get("entity_id") or best.get("entityId") or city_id
                entity_type = best.get("entity_type") or best.get("entityType") or "city"
                orig_url = best.get("order_url") or best.get("url") or ""

                if orig_url:
                    full_url = orig_url if orig_url.startswith("http") else f"https://www.zomato.com{orig_url}"
                else:
                    slug = re.sub(r"[^a-z0-9]+", "-", (city_name or location.lower())).strip("-")
                    full_url = f"https://www.zomato.com/{slug}/delivery"

                if not city_id:
                    for slug_k, cid_v in ZOMATO_CITY_IDS.items():
                        if f"/{slug_k}/" in full_url.lower():
                            city_id = cid_v
                            entity_id = cid_v
                            entity_type = "city"
                            break

                return {
                    "city_id": city_id,
                    "entity_id": entity_id,
                    "entity_type": entity_type,
                    "delivery_url": full_url,
                    "area_tokens": area_tokens,
                }
        except Exception as e:
            print(f"Zomato location check ({query}):", e)

    # Fallback if location/search API was blocked on datacenter IP but city is known
    if city_slug in ZOMATO_CITY_IDS:
        cid = ZOMATO_CITY_IDS[city_slug]
        return {
            "city_id": cid,
            "entity_id": cid,
            "entity_type": "city",
            "delivery_url": f"https://www.zomato.com/{city_slug}/delivery",
            "area_tokens": area_tokens,
        }

    print(f"Zomato not serviceable in '{area}'")
    return None

def _collect_zomato_brand_urls(obj, brand_parts, found):
    if isinstance(obj, dict):
        for k in ("orderUrl", "resUrl", "url", "clickUrl"):
            val = obj.get(k)
            if isinstance(val, str) and "/" in val:
                low = val.lower()
                if all(p in low for p in brand_parts) and "/delivery" not in low and "/restaurants" not in low:
                    if val not in found:
                        found.append(val)
        for v in obj.values():
            _collect_zomato_brand_urls(v, brand_parts, found)
    elif isinstance(obj, list):
        for it in obj:
            _collect_zomato_brand_urls(it, brand_parts, found)

def _extract_zomato_menu_dishes(obj, items):
    if isinstance(obj, dict):
        name = obj.get("name")
        raw_price = obj.get("price") or obj.get("min_price") or obj.get("display_price") or obj.get("default_price")
        if isinstance(name, str) and raw_price and not obj.get("cuisines") and not obj.get("resId"):
            m = re.search(r"(\d+(?:\.\d+)?)", str(raw_price))
            if m:
                price = float(m.group(1))
                if 20 < price < 2500:
                    items.append({"name": clean_name(name), "price": price})
                    return
        for v in obj.values():
            _extract_zomato_menu_dishes(v, items)
    elif isinstance(obj, list):
        for it in obj:
            _extract_zomato_menu_dishes(it, items)

async def _fetch_zomato_all(page, location: str, area: str, dish: str, brand: str = ""):
    items = []
    try:
        await page.get("https://www.zomato.com/")
        await page.sleep(2.0)

        loc_ctx = await _resolve_zomato_location(page, area, location)
        if not loc_ctx:
            return []

        city_id = loc_ctx["city_id"]
        entity_id = loc_ctx["entity_id"]
        entity_type = loc_ctx["entity_type"]
        delivery_url = loc_ctx["delivery_url"]
        area_tokens = loc_ctx["area_tokens"]
        main_cat = get_main_category(dish)
        exclusive_owner = get_exclusive_owner(dish)

        # 1. Exact Brand Match
        if brand:
            brand_parts = [w for w in re.sub(r"[^a-z0-9\s]", "", brand.lower()).split() if len(w) > 1]
            core_parts = [w for w in brand_parts if w not in GENERIC_FOOD_WORDS] or brand_parts[:1]
            found_urls = []

            for sq in [f"{brand} {area}", brand, f"{brand} {location}"]:
                params = f"q={urllib.parse.quote(sq)}"
                if city_id:
                    params += f"&cityId={city_id}&entityType={entity_type}&entityId={entity_id}"
                suggest_url = f"https://www.zomato.com/webroutes/search/autoSuggest?{params}"
                raw_suggest = await page.evaluate(
                    f"""(async () => {{
                        const r = await fetch("{suggest_url}", {{
                            credentials: "include",
                            headers: {{ "accept": "application/json", "x-requested-with": "XMLHttpRequest" }}
                        }});
                        return r.ok ? await r.text() : "";
                    }})()""",
                    await_promise=True,
                )
                suggest_data = json.loads(raw_suggest) if raw_suggest and raw_suggest.strip().startswith("{") else {}
                _collect_zomato_brand_urls(suggest_data, brand_parts, found_urls)
                if not found_urls and core_parts:
                    _collect_zomato_brand_urls(suggest_data, core_parts, found_urls)
                if found_urls:
                    break

            chosen_url = None
            if found_urls:
                local_matches = [u for u in found_urls if any(tok in u.lower() for tok in area_tokens)]
                chosen_url = local_matches[0] if local_matches else found_urls[0]

            # Backup: Web search discovery for local Zomato store URL (e.g. /mumbai/dominos-pizza-1-charni-road/order)
            if not chosen_url:
                discovered = await asyncio.to_thread(_discover_zomato_store_url_sync, brand, area, location)
                if discovered:
                    chosen_url = discovered

            if chosen_url:
                raw_url = chosen_url.replace("https://www.zomato.com", "").split("?")[0].rstrip("/")
                raw_url = re.sub(r"/(book|info|menu|reviews|photos|order)$", "", raw_url)
                order_path = f"{raw_url}/order"
                full_order_url = f"https://www.zomato.com{order_path}"

                menu_api = f"https://www.zomato.com/webroutes/getPage?page_url={urllib.parse.quote(order_path)}"
                raw_menu = await page.evaluate(
                    f"""(async () => {{
                        const r = await fetch("{menu_api}", {{
                            credentials: "include",
                            headers: {{ "accept": "application/json", "x-requested-with": "XMLHttpRequest" }}
                        }});
                        return r.ok ? await r.text() : "";
                    }})()""",
                    await_promise=True,
                )
                all_dishes = []
                if raw_menu and raw_menu.strip().startswith("{"):
                    _extract_zomato_menu_dishes(json.loads(raw_menu), all_dishes)

                if not all_dishes:
                    await page.get(full_order_url)
                    await page.sleep(2.5)
                    for _ in range(3):
                        await page.evaluate("window.scrollBy(0, 1400)")
                        await page.sleep(0.5)

                    raw_dom = await page.evaluate("""
                    (() => {
                        const out = [];
                        const seen = new Set();
                        for (const h of document.querySelectorAll('h3, h4')) {
                            const name = (h.innerText || "").trim();
                            if (!name || name.length < 3 || name.length > 90 || seen.has(name)) continue;
                            let box = h.parentElement;
                            for (let i = 0; i < 4 && box; i++) {
                                const m = (box.innerText || "").match(/₹\\s?(\\d+(?:\\.\\d+)?)(?!\\s*(?:off|cashback|save|discount))/i);
                                if (m) {
                                    const p = parseFloat(m[1]);
                                    if (p >= 25 && p <= 2500) {
                                        seen.add(name);
                                        out.push({ name, price: p });
                                        break;
                                    }
                                }
                                box = box.parentElement;
                            }
                        }
                        return JSON.stringify(out);
                    })()
                    """)
                    all_dishes = json.loads(raw_dom) if raw_dom else []

                matches = [{**it, "score": dish_relevance_score(it["name"], dish)} for it in all_dishes if dish_relevance_score(it["name"], dish) > 0]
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
                        "url": build_zomato_order_url(full_order_url, exact_name)
                    })

        if exclusive_owner:
            return items

        # 2. General Zomato Restaurants
        sep = "&" if "?" in delivery_url else "?"
        await page.get(f"{delivery_url}{sep}q={urllib.parse.quote(main_cat)}")
        await page.sleep(2.5)

        final_url = (await page.evaluate("window.location.href") or "").lower()
        if not any(tok in final_url for tok in area_tokens) and not any(f"/{c}/" in final_url for c in ZOMATO_CITY_IDS if c in " ".join(area_tokens)):
            print(f"Zomato redirected to wrong city ({final_url}), skipping fake results.")
            return items

        for _ in range(2):
            await page.evaluate("window.scrollBy(0, 850)")
            await page.sleep(0.7)

        rule = CATEGORY_RULES.get(main_cat, {"allow": [main_cat], "block": []})
        allow_js = json.dumps(rule["allow"])
        block_js = json.dumps(rule["block"])
        cat_js = json.dumps(main_cat)

        raw_gen = await page.evaluate(f"""
        (() => {{
            const allowWords = {allow_js};
            const blockWords = {block_js};
            const mainCat = {cat_js};
            const list = [];
            const seen = new Set();

            for (const h4 of document.querySelectorAll('h4, p[class*="sc-"]')) {{
                const restName = (h4.innerText || "").trim();
                if (!restName || restName.includes(",") || restName.includes("₹") || restName.length < 3 || restName.length > 55) continue;
                const lowName = restName.toLowerCase();
                if (seen.has(lowName)) continue;

                let card = h4.parentElement;
                let price = 0;
                let href = "";
                let cardText = "";

                for (let i = 0; i < 6 && card; i++) {{
                    const t = card.innerText || "";
                    const m = t.match(/₹\\s?(\\d+)(?!\\s*(?:off|cashback|save|discount))/i);
                    const a = h4.closest('a[href]') || card.querySelector('a[href*="/order"]') || card.querySelector('a[href*="/info"]') || card.closest('a[href]');
                    if (m && a && a.href) {{
                        price = parseInt(m[1], 10);
                        cardText = t.toLowerCase();
                        if (cardText.includes("for two")) price = Math.round(price / 2);
                        href = a.href;
                        break;
                    }}
                    card = card.parentElement;
                }}

                if (!price || price < 35 || price > 1500) continue;
                if (!href || href.includes("/restaurants?") || href.includes("/delivery?")) continue;

                const nameHasCat = mainCat && lowName.includes(mainCat);
                if (!nameHasCat) {{
                    if (blockWords.some(b => lowName.includes(b) || cardText.includes(b))) continue;
                    if (allowWords.length && !allowWords.some(a => cardText.includes(a))) continue;
                }}

                seen.add(lowName);
                list.push({{ restaurant: restName, price: price, url: href }});
                if (list.length >= 5) break;
            }}
            return JSON.stringify(list);
        }})()
        """)
        parsed = json.loads(raw_gen) if raw_gen else []
        dish_title = clean_name(dish.title())

        for z in parsed:
            items.append({
                "app": "Zomato",
                "restaurant": clean_name(z["restaurant"]),
                "dish_name": f"{dish_title} (Menu Est.)",
                "base_price": z["price"],
                "delivery_fee": 40,
                "packaging_fee": 20,
                "platform_fee": 10,
                "discount": 0,
                "url": build_zomato_order_url(z["url"], dish_title)
            })
    except Exception as e:
        print("Zomato error:", e)
    return items

# ---------------- MAIN RUNNER ----------------
def _cleanup_profile_locks():
    for fname in ("SingletonLock", "SingletonSocket", "SingletonCookie"):
        fpath = os.path.join(PROFILE_DIR, fname)
        try:
            if os.path.lexists(fpath):
                os.remove(fpath)
        except Exception:
            pass

async def _run_nodriver(dish: str, location: str, brand: str = "", lat=None, lng=None, area: str = ""):
    if lat is None or lng is None:
        return []

    results = []
    seen_keys = set()
    raw_city_slug = re.sub(r"[^a-z0-9]+", "-", (location or "").lower().strip()).strip("-")
    browser = None

    def add_unique(items):
        for it in items:
            if not it:
                continue
            key = (it["app"], norm_brand(it["restaurant"]), it["dish_name"].lower())
            if key not in seen_keys:
                seen_keys.add(key)
                results.append(it)

    try:
        os.makedirs(PROFILE_DIR, exist_ok=True)
        _cleanup_profile_locks()

        is_linux = sys.platform.startswith("linux")
        start_kwargs = {
            "headless": False,
            "user_data_dir": PROFILE_DIR,
        }
        if is_linux:
            start_kwargs["sandbox"] = False
            start_kwargs["browser_args"] = [
                "--no-sandbox",
                "--disable-dev-shm-usage",
                "--disable-gpu",
                "--disable-blink-features=AutomationControlled",
                "--window-size=1280,800",
            ]

        browser = await uc.start(**start_kwargs)

        # 1. SWIGGY LIVE
        page = await browser.get("https://www.swiggy.com/")
        await page.sleep(2.5)
        await _set_swiggy_location_cookies(page, lat, lng, area or location)

        if brand:
            clean_q = get_short_brand_query(brand, dish)
            data_b = await _fetch_swiggy_api(browser, page, lat, lng, clean_q)
            if data_b and not is_swiggy_unserviceable(data_b):
                cand_b = []
                extract_swiggy_candidates(data_b, cand_b, raw_city_slug, lat, lng)
                add_unique(pick_swiggy_items(cand_b, dish, brand=brand, limit=3))

        data_g = await _fetch_swiggy_api(browser, page, lat, lng, dish)
        if data_g and not is_swiggy_unserviceable(data_g):
            cand_g = []
            extract_swiggy_candidates(data_g, cand_g, raw_city_slug, lat, lng)
            add_unique(pick_swiggy_items(cand_g, dish, brand=brand, limit=6))

        # 2. ZOMATO LIVE
        z_items = await _fetch_zomato_all(page, location, area or location, dish, brand)
        add_unique(z_items)

        counts = {
            "Swiggy": sum(1 for r in results if r["app"] == "Swiggy"),
            "Zomato": sum(1 for r in results if r["app"] == "Zomato"),
        }
        print(f"Live results ({area or location} @ {lat},{lng}):", counts)

    except Exception as e:
        print("nodriver main error:", e)
    finally:
        if browser:
            try:
                browser.stop()
            except Exception:
                pass
        _cleanup_profile_locks()

    return results

def _thread_wrapper(dish: str, location: str, brand: str, lat, lng, area: str):
    if sys.platform == "win32":
        asyncio.set_event_loop_policy(asyncio.WindowsProactorEventLoopPolicy())
    return asyncio.run(_run_nodriver(dish, location, brand, lat, lng, area))

async def fetch_all_prices(dish: str, location: str, brand: str = "", lat=None, lng=None, area: str = ""):
    return await asyncio.to_thread(_thread_wrapper, dish, location, brand, lat, lng, area)
