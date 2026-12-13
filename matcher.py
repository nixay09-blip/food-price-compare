import re

GENERIC_FOOD_WORDS = {
    "pizza", "pizzas", "burger", "burgers", "biryani", "cafe",
    "kitchen", "restaurant", "express", "india", "pure", "veg", "foods", "food"
}

# Brand-exclusive dishes: ye sirf apne asli brand ke under hi match honge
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

def normalize_brand(name: str) -> str:
    name = (name or "").lower().strip()
    name = re.sub(r"[^a-z0-9\s]", "", name)
    for word in ["restaurant", "cafe", "kitchen", "india", "pure veg"]:
        name = re.sub(rf"\b{word}\b", "", name)
    return " ".join(name.split())

def get_exclusive_owner(dish_name: str) -> str:
    low = (dish_name or "").lower()
    for keyword, owner in EXCLUSIVE_DISH_BRANDS.items():
        if keyword in low:
            return owner
    return ""

def is_brand_match(rest_name: str, target_brand: str) -> bool:
    r = normalize_brand(rest_name)
    t = normalize_brand(target_brand)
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

def calculate_best_deal(raw_items: list, target_brand: str = ""):
    processed = []

    for item in raw_items:
        base = float(item.get("base_price", 0))
        if base <= 0:
            continue

        # Block fake cross-brand matches for signature items
        owner = get_exclusive_owner(item.get("dish_name", ""))
        if owner and owner not in normalize_brand(item.get("restaurant", "")):
            continue

        delivery = float(item.get("delivery_fee", 0))
        packaging = float(item.get("packaging_fee", 0))
        platform = float(item.get("platform_fee", 0))
        discount = float(item.get("discount", 0))
        gst = round(base * 0.05, 2)
        final_price = round(max(0, base + delivery + packaging + platform + gst - discount), 2)

        processed.append({
            **item,
            "gst": gst,
            "final_price": final_price,
            "brand_key": normalize_brand(item.get("restaurant", ""))
        })

    processed.sort(key=lambda x: x["final_price"])

    target_brand_options = []
    other_options = []

    if target_brand.strip():
        per_app_target = {}
        for item in processed:
            if is_brand_match(item["restaurant"], target_brand):
                if item["app"] not in per_app_target:
                    per_app_target[item["app"]] = item
            else:
                other_options.append(item)
        target_brand_options = sorted(per_app_target.values(), key=lambda x: x["final_price"])
    else:
        other_options = processed

    same_brand_groups = []
    if not target_brand.strip():
        brand_map = {}
        for item in processed:
            key = item["brand_key"]
            if key:
                brand_map.setdefault(key, []).append(item)

        for key, items in brand_map.items():
            apps = {i["app"] for i in items}
            if len(apps) >= 2:
                per_app = {}
                for i in items:
                    if i["app"] not in per_app:
                        per_app[i["app"]] = i
                sorted_g = sorted(per_app.values(), key=lambda x: x["final_price"])
                same_brand_groups.append({
                    "brand_name": sorted_g[0]["restaurant"],
                    "options": sorted_g
                })

    return {
        "best_overall": processed[0] if processed else None,
        "target_brand_options": target_brand_options,
        "same_brand_groups": same_brand_groups,
        "other_options": other_options,
        "all_options": processed
    }