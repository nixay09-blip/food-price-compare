from difflib import SequenceMatcher
import json
import os
import re
import urllib.parse
import urllib.request

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()

SWIGGY_DEFAULT_DELIVERY = 39.0
ZOMATO_DEFAULT_DELIVERY = 35.0
SWIGGY_DEFAULT_PLATFORM = 12.0
ZOMATO_DEFAULT_PLATFORM = 14.99
DEFAULT_PACKAGING = 10.0

GENERIC_WORDS = {
    "restaurant", "restaurants", "cafe", "kitchen", "india", "pure", "veg",
    "foods", "food", "express", "locality", "outlet", "store", "the", "by",
    "delivery", "online", "original", "official", "family", "dining",
}

FOOD_SUFFIX_WORDS = {
    "pizza", "pizzas", "burger", "burgers", "biryani", "coffee", "bakery",
    "kitchen", "cafe", "wraps", "rolls", "momos", "momo", "desserts", "sweets",
}

AMBIGUOUS_BRAND_WORDS = {
    "king", "hut", "singh", "point", "house", "box", "hub", "club", "adda",
    "story", "blues", "wok", "bowl", "slice", "crust", "bite", "bites",
    "treat", "treats", "delight", "fresh", "tasty", "hot", "spicy", "royal",
    "shahi", "desi", "indian", "mumbai", "delhi", "pune", "surat", "night",
    "street", "corner", "world", "palace", "garden", "station", "factory",
    "company", "bros", "brothers", "darbar", "mahal", "junction", "bistro",
    "central", "nation", "empire", "republic", "bar", "stop", "spot", "zone",
}

BRAND_ALIASES = {
    "mcd": "mcdonalds",
    "mcdonald": "mcdonalds",
    "mcdonalds": "mcdonalds",
    "mcdelivery": "mcdonalds",
    "bk": "burger king",
    "burgerking": "burger king",
    "burger king": "burger king",
    "domino": "dominos",
    "dominos": "dominos",
    "dominos pizza": "dominos",
    "domino pizza": "dominos",
    "pizzahut": "pizza hut",
    "pizza hut": "pizza hut",
    "lapinoz": "la pinoz",
    "la pinoz": "la pinoz",
    "la pinoz pizza": "la pinoz",
    "lapino": "la pinoz",
    "ovenstory": "oven story",
    "oven story": "oven story",
    "oven story pizza": "oven story",
    "mojo": "mojo pizza",
    "mojopizza": "mojo pizza",
    "mojo pizza": "mojo pizza",
    "mojo pizza 2x toppings": "mojo pizza",
    "box8": "box8",
    "box 8": "box8",
    "box8 desi meals": "box8",
    "kfc": "kfc",
    "subway": "subway",
    "wendy": "wendys",
    "wendys": "wendys",
    "wendys burgers": "wendys",
    "wowmomo": "wow momo",
    "wow momo": "wow momo",
    "behrouz": "behrouz biryani",
    "behrouz biryani": "behrouz biryani",
    "bbk": "biryani by kilo",
    "biryani by kilo": "biryani by kilo",
    "biryani blues": "biryani blues",
    "faasos": "faasos",
    "starbucks": "starbucks",
    "starbucks coffee": "starbucks",
    "theobroma": "theobroma",
    "good flippin": "good flippin burgers",
    "good flippin burgers": "good flippin burgers",
    "burger singh": "burger singh",
    "chinese wok": "chinese wok",
    "taco bell": "taco bell",
    "popeyes": "popeyes",
    "chaayos": "chaayos",
    "chai point": "chai point",
    "haldiram": "haldirams",
    "haldirams": "haldirams",
    "bikanervala": "bikanervala",
    "naturals": "natural ice cream",
    "natural ice cream": "natural ice cream",
    "baskin robbins": "baskin robbins",
    "sweet truth": "sweet truth",
    "lunchbox": "lunchbox",
    "the good bowl": "the good bowl",
    "firangi bake": "firangi bake",
    "california burrito": "california burrito",
    "jumboking": "jumboking",
    "jumboking burgers": "jumboking",
}

SIZE_MAP = {
    "r": "regular", "reg": "regular", "regular": "regular", "small": "regular", "s": "regular",
    "m": "medium", "med": "medium", "medium": "medium",
    "l": "large", "lrg": "large", "large": "large", "big": "large",
}


def strip_locality_tag(name: str) -> str:
    s = re.sub(r"\(.*?\)|\[.*?\]", " ", name or "")
    s = re.split(r"\s[-|–—]\s|,", s)[0]
    return re.sub(r"\s+", " ", s).strip()


def canonical_brand_key(name: str) -> str:
    base = strip_locality_tag(name).lower()
    base = re.sub(r"['’`]", "", base)
    base = re.sub(r"[^a-z0-9\s]", " ", base)
    tokens = [w for w in base.split() if w and w not in GENERIC_WORDS]
    joined = " ".join(tokens).strip()

    if not joined:
        return re.sub(r"[^a-z0-9]", "", (name or "").lower())

    if joined in BRAND_ALIASES:
        return BRAND_ALIASES[joined]

    compact = joined.replace(" ", "")
    if compact in BRAND_ALIASES:
        return BRAND_ALIASES[compact]

    for alias in sorted(BRAND_ALIASES.keys(), key=len, reverse=True):
        if len(alias) >= 4 and (joined == alias or joined.startswith(alias + " ")):
            return BRAND_ALIASES[alias]

    return joined


def _safe_core_name(key: str) -> str:
    words = key.split()
    if len(words) < 2:
        return ""
    trimmed = list(words)
    while len(trimmed) > 1 and trimmed[-1] in FOOD_SUFFIX_WORDS:
        trimmed.pop()
    if len(trimmed) == len(words):
        return ""
    core = " ".join(trimmed)
    if len(core) >= 5 and core not in AMBIGUOUS_BRAND_WORDS:
        return core
    return ""


def brands_are_same(name_a: str, name_b: str) -> bool:
    key_a = canonical_brand_key(name_a)
    key_b = canonical_brand_key(name_b)
    if not key_a or not key_b:
        return False
    if key_a == key_b:
        return True

    shorter, longer = (key_a, key_b) if len(key_a) <= len(key_b) else (key_b, key_a)
    if len(shorter) >= 4 and shorter not in AMBIGUOUS_BRAND_WORDS:
        if re.search(rf"\b{re.escape(shorter)}\b", longer):
            if " " in shorter or len(shorter) >= 6 or len(longer.split()) <= 2:
                return True

    core_a = _safe_core_name(key_a) or key_a
    core_b = _safe_core_name(key_b) or key_b
    if core_a == core_b and core_a not in AMBIGUOUS_BRAND_WORDS and len(core_a) >= 5:
        return True

    if abs(len(key_a) - len(key_b)) <= 3 and len(shorter) >= 6:
        if SequenceMatcher(None, key_a, key_b).ratio() >= 0.90:
            return True

    return False


def matches_target_brand(restaurant_name: str, target_brand: str) -> bool:
    if not target_brand or not target_brand.strip():
        return False
    return brands_are_same(restaurant_name, target_brand)


# ---------------- SMART PAIRWISE & GEMINI AI DISH MATCHER ----------------
def _extract_size_tag(dish_name: str) -> str:
    tokens = re.findall(r"[a-z]+", (dish_name or "").lower())
    for t in tokens:
        if t in SIZE_MAP:
            return SIZE_MAP[t]
    return ""


def _dish_pair_similarity(dish_a: str, dish_b: str) -> float:
    a_clean = re.sub(r"[^a-z0-9\s]", " ", (dish_a or "").lower()).strip()
    b_clean = re.sub(r"[^a-z0-9\s]", " ", (dish_b or "").lower()).strip()
    if not a_clean or not b_clean:
        return 0.0

    # Penalize size mismatch (e.g. Regular vs Large) or leading count mismatch (e.g. "2 Fries" vs "Fries")
    size_a, size_b = _extract_size_tag(dish_a), _extract_size_tag(dish_b)
    size_penalty = 0.25 if (size_a and size_b and size_a != size_b) else 0.0

    num_a = re.findall(r"^\s*(\d+)\b", a_clean)
    num_b = re.findall(r"^\s*(\d+)\b", b_clean)
    qty_penalty = 0.35 if (num_a != num_b) else 0.0

    ratio = SequenceMatcher(None, a_clean, b_clean).ratio()
    return max(0.0, ratio - size_penalty - qty_penalty)


def _gemini_pick_best_pair(query_dish: str, swiggy_opts: list, zomato_opts: list):
    """Uses Gemini Flash (if GEMINI_API_KEY is set in Render) to pick the exact same dish+size pair."""
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key or not swiggy_opts or not zomato_opts:
        return None

    try:
        s_list = [{"idx": i, "name": o["dish_name"], "price": o["base_price"]} for i, o in enumerate(swiggy_opts[:5])]
        z_list = [{"idx": i, "name": o["dish_name"], "price": o["base_price"]} for i, o in enumerate(zomato_opts[:5])]

        prompt = (
            f'User searched for dish: "{query_dish}". '
            f'Pick the single best matching pair (same dish & same size/quantity, avoid combos/2-packs unless asked) '
            f'from Swiggy={json.dumps(s_list)} and Zomato={json.dumps(z_list)}. '
            f'Return ONLY valid JSON: {{"swiggy_idx": 0, "zomato_idx": 0, "same_dish": true}}'
        )

        url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.0-flash:generateContent?key={urllib.parse.quote(api_key)}"
        payload = json.dumps({
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"temperature": 0.0, "responseMimeType": "application/json"},
        }).encode("utf-8")

        req = urllib.request.Request(
            url,
            data=payload,
            method="POST",
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=3.0) as resp:
            data = json.loads(resp.read().decode("utf-8"))

        text = data["candidates"][0]["content"]["parts"][0]["text"]
        parsed = json.loads(text)
        si = int(parsed.get("swiggy_idx", 0))
        zi = int(parsed.get("zomato_idx", 0))
        same_dish = bool(parsed.get("same_dish", False))
        if 0 <= si < len(swiggy_opts) and 0 <= zi < len(zomato_opts):
            return swiggy_opts[si], zomato_opts[zi], same_dish
    except Exception as e:
        print("Gemini matcher fallback to pairwise math:", e)
    return None


def _pick_best_target_pair(swiggy_opts: list, zomato_opts: list) -> list:
    """Picks the best Swiggy & Zomato pair for the target brand using Gemini AI or Pairwise Fuzzy Math."""
    if not swiggy_opts and not zomato_opts:
        return []
    if swiggy_opts and not zomato_opts:
        return [swiggy_opts[0]]
    if zomato_opts and not swiggy_opts:
        return [zomato_opts[0]]

    query_dish = swiggy_opts[0].get("query_dish") or zomato_opts[0].get("query_dish") or ""

    # 1. Try Gemini AI Reranker first (if key is configured)
    ai_pick = _gemini_pick_best_pair(query_dish, swiggy_opts, zomato_opts)
    if ai_pick:
        s_best, z_best, same_dish = ai_pick
        s_best = {**s_best, "same_dish_pair": same_dish}
        z_best = {**z_best, "same_dish_pair": same_dish}
        return sorted([s_best, z_best], key=lambda x: (0 if x["is_open"] else 1, x["final_price"]))

    # 2. Zero-hardcoding Pairwise Math Fallback
    best_pair = (swiggy_opts[0], zomato_opts[0])
    best_score = -1.0

    for si, s in enumerate(swiggy_opts[:5]):
        for zi, z in enumerate(zomato_opts[:5]):
            sim = _dish_pair_similarity(s["dish_name"], z["dish_name"])
            # Slight preference for higher-ranked query matches (smaller si, zi)
            rank_bonus = max(0.0, 0.12 - (si + zi) * 0.02)
            total_score = sim + rank_bonus
            if total_score > best_score:
                best_score = total_score
                best_pair = (s, z)

    s_best, z_best = best_pair
    is_same = _dish_pair_similarity(s_best["dish_name"], z_best["dish_name"]) >= 0.72
    s_best = {**s_best, "same_dish_pair": is_same}
    z_best = {**z_best, "same_dish_pair": is_same}
    return sorted([s_best, z_best], key=lambda x: (0 if x["is_open"] else 1, x["final_price"]))


def enrich_item(raw: dict) -> dict:
    app_name = raw.get("app", "Swiggy")
    def_del = SWIGGY_DEFAULT_DELIVERY if app_name == "Swiggy" else ZOMATO_DEFAULT_DELIVERY
    def_plat = SWIGGY_DEFAULT_PLATFORM if app_name == "Swiggy" else ZOMATO_DEFAULT_PLATFORM

    base_price = round(float(raw.get("base_price") or 0), 2)
    delivery_fee = round(float(raw["delivery_fee"]), 2) if raw.get("delivery_fee") is not None else def_del
    delivery_fee_source = raw.get("delivery_fee_source") or "est"
    packaging_fee = round(float(raw["packaging_fee"]), 2) if raw.get("packaging_fee") is not None else DEFAULT_PACKAGING
    platform_fee = round(float(raw["platform_fee"]), 2) if raw.get("platform_fee") is not None else def_plat
    discount = round(float(raw.get("discount") or 0), 2)
    gst = round(max(0.0, base_price - discount + packaging_fee) * 0.05 + platform_fee * 0.18, 2)
    final_price = round(max(0.0, base_price + delivery_fee + packaging_fee + platform_fee + gst - discount), 2)
    dist_km = float(raw["distance_km"]) if raw.get("distance_km") is not None else 99.0
    offers = raw.get("offers") if isinstance(raw.get("offers"), list) else []

    return {
        "app": app_name,
        "query_dish": raw.get("query_dish", ""),
        "restaurant": raw.get("restaurant", "Restaurant"),
        "locality": raw.get("locality", ""),
        "dish_name": raw.get("dish_name", ""),
        "base_price": base_price,
        "delivery_fee": delivery_fee,
        "delivery_fee_source": delivery_fee_source,
        "packaging_fee": packaging_fee,
        "platform_fee": platform_fee,
        "gst": gst,
        "discount": discount,
        "final_price": final_price,
        "offers": offers,
        "distance_km": round(dist_km, 2),
        "is_open": bool(raw.get("is_open", True)),
        "same_dish_pair": True,
        "url": raw.get("url", ""),
    }


def _slot_priority(item: dict) -> tuple:
    return (0 if item.get("is_open", True) else 1, round(item.get("distance_km", 99.0), 1), item["final_price"])


def _dedupe_per_app_and_brand(items: list) -> list:
    best_map = {}
    for item in items:
        if item["base_price"] <= 0:
            continue
        app = item["app"]
        b_key = canonical_brand_key(item["restaurant"])

        matched_key = None
        for (ex_app, ex_brand) in best_map:
            if ex_app == app and (ex_brand == b_key or brands_are_same(ex_brand, b_key)):
                matched_key = (ex_app, ex_brand)
                break

        slot = matched_key or (app, b_key)
        if slot not in best_map or _slot_priority(item) < _slot_priority(best_map[slot]):
            best_map[slot] = item

    return sorted(best_map.values(), key=lambda x: (0 if x["is_open"] else 1, x["final_price"], x["base_price"]))


def calculate_best_deal(raw_results: list, target_brand: str = "") -> dict:
    enriched = [enrich_item(r) for r in (raw_results or []) if isinstance(r, dict) and (r.get("base_price") or 0) > 0]
    if not enriched:
        return {
            "all_options": [],
            "best_overall": None,
            "target_brand_options": [],
            "same_brand_groups": [],
            "other_options": [],
        }

    target_brand_clean = (target_brand or "").strip()
    target_brand_options = []
    non_target_raw = []

    if target_brand_clean:
        swiggy_targets = []
        zomato_targets = []
        for opt in enriched:
            if matches_target_brand(opt["restaurant"], target_brand_clean):
                if opt["app"] == "Swiggy":
                    swiggy_targets.append(opt)
                elif opt["app"] == "Zomato":
                    zomato_targets.append(opt)
            else:
                non_target_raw.append(opt)

        target_brand_options = _pick_best_target_pair(swiggy_targets, zomato_targets)
        other_options = _dedupe_per_app_and_brand(non_target_raw)
        all_options = sorted(
            target_brand_options + other_options,
            key=lambda x: (0 if x["is_open"] else 1, x["final_price"], x["base_price"]),
        )
    else:
        all_options = _dedupe_per_app_and_brand(enriched)
        other_options = list(all_options)

    best_overall = all_options[0] if all_options else None

    brand_clusters = []
    for opt in all_options:
        placed = False
        for cluster in brand_clusters:
            if brands_are_same(cluster["key"], opt["restaurant"]):
                app = opt["app"]
                if app not in cluster["by_app"] or _slot_priority(opt) < _slot_priority(cluster["by_app"][app]):
                    cluster["by_app"][app] = opt
                placed = True
                break
        if not placed:
            clean_label = strip_locality_tag(opt["restaurant"]) or opt["restaurant"]
            brand_clusters.append({
                "key": canonical_brand_key(opt["restaurant"]),
                "brand_name": clean_label,
                "by_app": {opt["app"]: opt},
            })

    same_brand_groups = []
    for cluster in brand_clusters:
        if len(cluster["by_app"]) >= 2:
            opts = sorted(cluster["by_app"].values(), key=lambda x: (0 if x["is_open"] else 1, x["final_price"]))
            savings = round(opts[-1]["final_price"] - opts[0]["final_price"], 2)
            same_brand_groups.append({
                "brand_name": cluster["brand_name"],
                "savings": savings,
                "options": opts,
            })

    same_brand_groups.sort(key=lambda g: (-g["savings"], g["options"][0]["final_price"]))

    return {
        "all_options": all_options,
        "best_overall": best_overall,
        "target_brand_options": target_brand_options,
        "same_brand_groups": same_brand_groups,
        "other_options": other_options,
    }
