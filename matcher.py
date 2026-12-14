from difflib import SequenceMatcher
import re

GENERIC_WORDS = {
    "restaurant", "restaurants", "cafe", "kitchen", "india", "pure", "veg",
    "foods", "food", "express", "locality", "outlet", "store", "the", "by",
    "delivery", "online", "original", "official", "family", "dining",
}

FOOD_SUFFIX_WORDS = {
    "pizza", "pizzas", "burger", "burgers", "biryani", "coffee", "bakery",
    "kitchen", "cafe", "wraps", "rolls", "momos", "momo", "desserts", "sweets",
}

# Common single words that should NEVER match a brand by themselves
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


def strip_locality_tag(name: str) -> str:
    """Removes '(Fort)', '[Colaba]', ', Mumbai' suffixes from restaurant names."""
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

    # Match known chain only at the START with a word boundary (prevents 'night king' matching)
    for alias in sorted(BRAND_ALIASES.keys(), key=len, reverse=True):
        if len(alias) >= 4 and (joined == alias or joined.startswith(alias + " ")):
            return BRAND_ALIASES[alias]

    return joined


def _safe_core_name(key: str) -> str:
    """Strips trailing food suffix ONLY when the remaining core is unique and non-ambiguous."""
    words = key.split()
    if len(words) < 2:
        return ""
    # Only strip trailing food words (never leading words like 'Burger' in 'Burger King')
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

    # Whole-word phrase containment (e.g. 'burger king' inside 'burger king fort')
    shorter, longer = (key_a, key_b) if len(key_a) <= len(key_b) else (key_b, key_a)
    if len(shorter) >= 4 and shorter not in AMBIGUOUS_BRAND_WORDS:
        if re.search(rf"\b{re.escape(shorter)}\b", longer):
            # Ensure we don't match a 1-word generic token inside a totally different brand
            if " " in shorter or len(shorter) >= 6 or len(longer.split()) <= 2:
                return True

    # Check safe trailing-suffix core (e.g. 'joeys pizza' == 'joeys')
    core_a = _safe_core_name(key_a) or key_a
    core_b = _safe_core_name(key_b) or key_b
    if core_a == core_b and core_a not in AMBIGUOUS_BRAND_WORDS and len(core_a) >= 5:
        return True

    # Strict fuzzy match only for near-identical full brand names (handles minor typos)
    if abs(len(key_a) - len(key_b)) <= 3 and len(shorter) >= 6:
        if SequenceMatcher(None, key_a, key_b).ratio() >= 0.90:
            return True

    return False


def matches_target_brand(restaurant_name: str, target_brand: str) -> bool:
    if not target_brand or not target_brand.strip():
        return False
    return brands_are_same(restaurant_name, target_brand)


def enrich_item(raw: dict) -> dict:
    base_price = round(float(raw.get("base_price") or 0), 2)
    delivery_fee = round(float(raw.get("delivery_fee") if raw.get("delivery_fee") is not None else 35), 2)
    packaging_fee = round(float(raw.get("packaging_fee") if raw.get("packaging_fee") is not None else 20), 2)
    platform_fee = round(float(raw.get("platform_fee") if raw.get("platform_fee") is not None else 10), 2)
    discount = round(float(raw.get("discount") or 0), 2)
    gst = round(base_price * 0.05, 2)
    final_price = round(max(0.0, base_price + delivery_fee + packaging_fee + platform_fee + gst - discount), 2)

    return {
        "app": raw.get("app", "Swiggy"),
        "restaurant": raw.get("restaurant", "Restaurant"),
        "dish_name": raw.get("dish_name", ""),
        "base_price": base_price,
        "delivery_fee": delivery_fee,
        "packaging_fee": packaging_fee,
        "platform_fee": platform_fee,
        "gst": gst,
        "discount": discount,
        "final_price": final_price,
        "distance_km": float(raw.get("distance_km") if raw.get("distance_km") is not None else 99.0),
        "url": raw.get("url", ""),
    }


def _dedupe_per_app_and_brand(items: list) -> list:
    """Keeps only the best single offer per (app, canonical_brand)."""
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
        if slot not in best_map:
            best_map[slot] = item
        else:
            prev = best_map[slot]
            prev_rank = (round(prev["distance_km"], 1), prev["final_price"])
            curr_rank = (round(item["distance_km"], 1), item["final_price"])
            if curr_rank < prev_rank:
                best_map[slot] = item

    return sorted(best_map.values(), key=lambda x: (x["final_price"], x["base_price"]))


def calculate_best_deal(raw_results: list, target_brand: str = "") -> dict:
    enriched = [enrich_item(r) for r in (raw_results or []) if isinstance(r, dict) and (r.get("base_price") or 0) > 0]
    all_options = _dedupe_per_app_and_brand(enriched)

    if not all_options:
        return {
            "all_options": [],
            "best_overall": None,
            "target_brand_options": [],
            "same_brand_groups": [],
            "other_options": [],
        }

    best_overall = all_options[0]
    target_brand_clean = (target_brand or "").strip()

    target_brand_options = []
    other_options = []

    if target_brand_clean:
        per_app_target = {}
        for opt in all_options:
            if matches_target_brand(opt["restaurant"], target_brand_clean):
                app = opt["app"]
                if app not in per_app_target or opt["final_price"] < per_app_target[app]["final_price"]:
                    per_app_target[app] = opt
            else:
                other_options.append(opt)

        target_brand_options = sorted(per_app_target.values(), key=lambda x: x["final_price"])
        other_options.sort(key=lambda x: (x["final_price"], x["base_price"]))
    else:
        other_options = list(all_options)

    brand_clusters = []
    for opt in all_options:
        placed = False
        for cluster in brand_clusters:
            if brands_are_same(cluster["key"], opt["restaurant"]):
                app = opt["app"]
                if app not in cluster["by_app"] or opt["final_price"] < cluster["by_app"][app]["final_price"]:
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
            opts = sorted(cluster["by_app"].values(), key=lambda x: x["final_price"])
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
