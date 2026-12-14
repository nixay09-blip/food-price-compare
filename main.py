from fastapi import FastAPI, HTTPException, Query
from fastapi.middleware.cors import CORSMiddleware
from fastapi.staticfiles import StaticFiles
from fastapi.responses import FileResponse
from pydantic import BaseModel
from typing import Optional
import asyncio
import json
import os
import re
import time
import urllib.parse
import urllib.request
from curl_cffi import requests as curl_requests

from scraper import fetch_all_prices
from matcher import calculate_best_deal

app = FastAPI(title="Food Compare")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=False,
    allow_methods=["*"],
    allow_headers=["*"],
)

if os.path.isdir("static"):
    app.mount("/static", StaticFiles(directory="static"), name="static")

CACHE = {}
CACHE_TTL = 300
SCRAPE_LOCK = asyncio.Lock()

POPULAR_DISHES = [
    {"name": "Crispy Veg Burger", "tag": "Burger"},
    {"name": "McAloo Tikki Burger", "tag": "Burger"},
    {"name": "Mexican McAloo Tikki Burger", "tag": "Burger"},
    {"name": "Veg Whopper", "tag": "Burger"},
    {"name": "McVeggie Burger", "tag": "Burger"},
    {"name": "Paneer Burger", "tag": "Burger"},
    {"name": "Chicken Burger", "tag": "Burger"},
    {"name": "Crispy Chicken Burger", "tag": "Burger"},
    {"name": "Margherita Pizza", "tag": "Pizza"},
    {"name": "Pizza Mania", "tag": "Pizza"},
    {"name": "Farmhouse Pizza", "tag": "Pizza"},
    {"name": "Peppy Paneer Pizza", "tag": "Pizza"},
    {"name": "Cheese Burst Pizza", "tag": "Pizza"},
    {"name": "Corn and Cheese Pizza", "tag": "Pizza"},
    {"name": "Tandoori Paneer Pizza", "tag": "Pizza"},
    {"name": "Chicken Dominator Pizza", "tag": "Pizza"},
    {"name": "Garlic Bread", "tag": "Sides"},
    {"name": "Paneer Biryani", "tag": "Biryani"},
    {"name": "Chicken Dum Biryani", "tag": "Biryani"},
    {"name": "Veg Dum Biryani", "tag": "Biryani"},
    {"name": "Hyderabadi Biryani", "tag": "Biryani"},
    {"name": "Masala Dosa", "tag": "South Indian"},
    {"name": "Idli Sambar", "tag": "South Indian"},
    {"name": "Pav Bhaji", "tag": "Street Food"},
    {"name": "Vada Pav", "tag": "Street Food"},
    {"name": "Chole Bhature", "tag": "North Indian"},
    {"name": "Paneer Butter Masala", "tag": "North Indian"},
    {"name": "Butter Chicken", "tag": "North Indian"},
    {"name": "Veg Thali", "tag": "Thali"},
    {"name": "Aloo Paratha", "tag": "Paratha"},
    {"name": "Veg Hakka Noodles", "tag": "Chinese"},
    {"name": "Veg Manchurian", "tag": "Chinese"},
    {"name": "Veg Momos", "tag": "Momos"},
    {"name": "Chicken Momos", "tag": "Momos"},
    {"name": "Paneer Tikka Roll", "tag": "Rolls"},
    {"name": "Chicken Shawarma", "tag": "Rolls"},
    {"name": "Grilled Cheese Sandwich", "tag": "Sandwich"},
    {"name": "White Sauce Pasta", "tag": "Pasta"},
    {"name": "Peri Peri Fries", "tag": "Sides"},
    {"name": "Cold Coffee", "tag": "Beverages"},
    {"name": "Choco Lava Cake", "tag": "Desserts"},
]

POPULAR_BRANDS = [
    {"name": "Burger King", "tag": "Burgers", "aliases": ["bk", "burgerking"], "direct_url": "https://www.burgerking.in/"},
    {"name": "McDonald's", "tag": "Burgers", "aliases": ["mcd", "mcdonalds", "mcdelivery"], "direct_url": "https://www.mcdelivery.co.in/"},
    {"name": "Domino's Pizza", "tag": "Pizza", "aliases": ["dominos", "domino"], "direct_url": "https://www.dominos.co.in/"},
    {"name": "Pizza Hut", "tag": "Pizza", "aliases": ["pizzahut"], "direct_url": "https://www.pizzahut.co.in/"},
    {"name": "KFC", "tag": "Burgers & Chicken", "aliases": ["kfc"], "direct_url": "https://online.kfc.co.in/"},
    {"name": "Subway", "tag": "Subs & Salads", "aliases": ["subway"], "direct_url": ""},
    {"name": "La Pino'z Pizza", "tag": "Pizza", "aliases": ["lapinoz", "lapino"], "direct_url": "https://lapinozpizza.in/"},
    {"name": "Oven Story Pizza", "tag": "Pizza", "aliases": ["ovenstory"], "direct_url": "https://www.ovenstory.in/"},
    {"name": "MOJO Pizza", "tag": "Pizza (EatClub)", "aliases": ["mojo", "mojopizza"], "direct_url": "https://eatclub.in/"},
    {"name": "BOX8", "tag": "Desi Meals (EatClub)", "aliases": ["box8", "eatclub"], "direct_url": "https://eatclub.in/"},
    {"name": "Wendy's Burgers", "tag": "Burgers", "aliases": ["wendys"], "direct_url": ""},
    {"name": "Good Flippin' Burgers", "tag": "Burgers", "aliases": ["goodflippin"], "direct_url": ""},
    {"name": "Burger Singh", "tag": "Burgers", "aliases": ["burgersingh"], "direct_url": ""},
    {"name": "Behrouz Biryani", "tag": "Biryani", "aliases": ["behrouz"], "direct_url": "https://www.behrouzbiryani.com/"},
    {"name": "Biryani By Kilo", "tag": "Biryani", "aliases": ["bbk", "biryanibykilo"], "direct_url": "https://biryanibykilo.com/"},
    {"name": "Faasos", "tag": "Wraps & Rolls", "aliases": ["faasos"], "direct_url": ""},
    {"name": "Wow! Momo", "tag": "Momos", "aliases": ["wowmomo"], "direct_url": ""},
    {"name": "Chinese Wok", "tag": "Chinese", "aliases": ["chinesewok"], "direct_url": ""},
    {"name": "Theobroma", "tag": "Bakery & Desserts", "aliases": ["theobroma"], "direct_url": "https://theobroma.in/"},
    {"name": "Starbucks Coffee", "tag": "Cafe", "aliases": ["starbucks"], "direct_url": ""},
]

SERVICEABLE_HUBS = [
    {"label": "CSMT (Fort)", "sublabel": "Mumbai, Maharashtra · 400001", "city": "Mumbai", "pin": "400001", "kw": "csmt fort churchgate marine lines", "lat": 18.9398, "lng": 72.8355},
    {"label": "Girgaon Chowpatty", "sublabel": "Mumbai, Maharashtra · 400004", "city": "Mumbai", "pin": "400004", "kw": "girgaon girgaum chowpatty charni road opera house", "lat": 18.9543, "lng": 72.8127},
    {"label": "Colaba", "sublabel": "Mumbai, Maharashtra · 400005", "city": "Mumbai", "pin": "400005", "kw": "colaba cuffe parade", "lat": 18.9067, "lng": 72.8147},
    {"label": "Lower Parel", "sublabel": "Mumbai, Maharashtra · 400013", "city": "Mumbai", "pin": "400013", "kw": "lower parel worli prabhadevi", "lat": 18.9977, "lng": 72.8376},
    {"label": "Dadar West", "sublabel": "Mumbai, Maharashtra · 400028", "city": "Mumbai", "pin": "400028", "kw": "dadar matunga mahim", "lat": 19.0178, "lng": 72.8478},
    {"label": "Bandra West", "sublabel": "Mumbai, Maharashtra · 400050", "city": "Mumbai", "pin": "400050", "kw": "bandra khar santacruz", "lat": 19.0596, "lng": 72.8295},
    {"label": "Andheri West", "sublabel": "Mumbai, Maharashtra · 400053", "city": "Mumbai", "pin": "400053", "kw": "andheri lokhandwala versova", "lat": 19.1364, "lng": 72.8296},
    {"label": "Powai", "sublabel": "Mumbai, Maharashtra · 400076", "city": "Mumbai", "pin": "400076", "kw": "powai hiranandani chandivali", "lat": 19.1176, "lng": 72.9060},
    {"label": "Goregaon West", "sublabel": "Mumbai, Maharashtra · 400062", "city": "Mumbai", "pin": "400062", "kw": "goregaon malad", "lat": 19.1663, "lng": 72.8526},
    {"label": "Borivali West", "sublabel": "Mumbai, Maharashtra · 400092", "city": "Mumbai", "pin": "400092", "kw": "borivali dahisar kandivali", "lat": 19.2307, "lng": 72.8567},
    {"label": "Thane West", "sublabel": "Thane, Maharashtra · 400601", "city": "Thane", "pin": "400601", "kw": "thane ghodbunder viviana", "lat": 19.2183, "lng": 72.9781},
    {"label": "Vashi", "sublabel": "Navi Mumbai, Maharashtra · 400703", "city": "Mumbai", "pin": "400703", "kw": "vashi nerul belapur navi mumbai", "lat": 19.0771, "lng": 72.9986},
    {"label": "Palghar West", "sublabel": "Palghar, Maharashtra · 401404", "city": "Palghar", "pin": "401404", "kw": "palghar mahim road", "lat": 19.6967, "lng": 72.7699},
    {"label": "Boisar", "sublabel": "Palghar District, Maharashtra · 401501", "city": "Boisar", "pin": "401501", "kw": "boisar tarapur", "lat": 19.8036, "lng": 72.7561},
    {"label": "Koregaon Park", "sublabel": "Pune, Maharashtra · 411001", "city": "Pune", "pin": "411001", "kw": "koregaon park kalyani nagar viman nagar", "lat": 18.5362, "lng": 73.8940},
    {"label": "Koramangala", "sublabel": "Bengaluru, Karnataka · 560034", "city": "Bangalore", "pin": "560034", "kw": "koramangala hsr layout", "lat": 12.9352, "lng": 77.6245},
    {"label": "Connaught Place", "sublabel": "New Delhi, Delhi · 110001", "city": "Delhi", "pin": "110001", "kw": "connaught place cp karol bagh", "lat": 28.6315, "lng": 77.2167},
    {"label": "Vesu", "sublabel": "Surat, Gujarat · 395007", "city": "Surat", "pin": "395007", "kw": "vesu piplod adajan", "lat": 21.1418, "lng": 72.7709},
]

METRO_QUICK_CITIES = {
    "mumbai", "thane", "navi mumbai", "pune", "delhi", "new delhi",
    "gurugram", "gurgaon", "noida", "ghaziabad", "faridabad",
    "bengaluru", "bangalore", "hyderabad", "chennai", "kolkata", "ahmedabad", "surat"
}

class SearchRequest(BaseModel):
    dish: str
    brand: str = ""
    location: str
    area: str = ""
    lat: Optional[float] = None
    lng: Optional[float] = None
    force_refresh: bool = False

def _norm(text: str) -> str:
    return re.sub(r"[^a-z0-9]", "", (text or "").lower())

def _clean_admin_name(text: str) -> str:
    t = re.sub(r"\b(City District|Suburban District|District|Taluka|Tehsil|Division)\b", "", text or "", flags=re.I)
    return re.sub(r"\s+", " ", t).strip(" ,")

def _http_get_json(url: str, timeout: int = 4):
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "FoodCompareIndia/1.2 (contact@foodpc.vercel.app)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))

# ---------- SWIGGY & ZOMATO LIVE PLACE AUTOCOMPLETE ----------
def _swiggy_place_autocomplete_sync(query: str):
    try:
        url = f"https://www.swiggy.com/dapi/misc/place-autocomplete?input={urllib.parse.quote(query)}&types="
        r = curl_requests.get(
            url,
            impersonate="chrome",
            headers={"Accept": "application/json", "Referer": "https://www.swiggy.com/"},
            timeout=5,
        )
        if r.status_code != 200:
            return []
        data = r.json()
        out = []
        for p in data.get("data") or []:
            sf = p.get("structured_formatting") or {}
            main_text = sf.get("main_text") or (p.get("description") or "").split(",")[0]
            sec_text = sf.get("secondary_text") or p.get("description") or ""
            place_id = p.get("place_id") or ""
            if not main_text or not place_id:
                continue
            out.append({
                "label": main_text.strip(),
                "sublabel": sec_text.strip(),
                "city": "",
                "place_id": place_id,
                "lat": None,
                "lng": None,
                "source": "swiggy",
            })
        return out[:6]
    except Exception as e:
        print("Swiggy autocomplete warning:", e)
        return []

def _swiggy_resolve_place_id_sync(place_id: str):
    try:
        url = f"https://www.swiggy.com/dapi/misc/address-recommend?place_id={urllib.parse.quote(place_id)}"
        r = curl_requests.get(
            url,
            impersonate="chrome",
            headers={"Accept": "application/json", "Referer": "https://www.swiggy.com/"},
            timeout=5,
        )
        if r.status_code != 200:
            return None
        items = r.json().get("data") or []
        if not items:
            return None
        first = items[0]
        loc = (first.get("geometry") or {}).get("location") or {}
        lat, lng = loc.get("lat"), loc.get("lng")
        if lat is None or lng is None:
            return None

        city = ""
        sublocality = ""
        for comp in first.get("address_components") or []:
            types = comp.get("types") or []
            if "locality" in types and not city:
                city = _clean_admin_name(comp.get("long_name", ""))
            elif ("sublocality_level_1" in types or "sublocality" in types) and not sublocality:
                sublocality = _clean_admin_name(comp.get("long_name", ""))
            elif "administrative_area_level_2" in types and not city:
                city = _clean_admin_name(comp.get("long_name", ""))

        formatted = first.get("formatted_address") or ""
        area_name = sublocality or formatted.split(",")[0].strip()
        return {
            "label": area_name or city,
            "sublabel": formatted,
            "city": city or area_name,
            "lat": round(float(lat), 5),
            "lng": round(float(lng), 5),
        }
    except Exception as e:
        print("Swiggy resolve place error:", e)
        return None

def _zomato_location_search_sync(query: str):
    try:
        url = f"https://www.zomato.com/webroutes/location/search?q={urllib.parse.quote(query)}"
        r = curl_requests.get(
            url,
            impersonate="chrome",
            headers={
                "Accept": "application/json",
                "Referer": "https://www.zomato.com/",
                "x-requested-with": "XMLHttpRequest",
            },
            timeout=5,
        )
        if r.status_code != 200:
            return []
        data = r.json()
        out = []
        for s in (data.get("locationSuggestions") or data.get("suggestions") or [])[:5]:
            title = (s.get("title") or s.get("name") or "").strip()
            city = _clean_admin_name(s.get("city_name") or "")
            lat = s.get("latitude") or s.get("lat")
            lng = s.get("longitude") or s.get("lng")
            if not title:
                continue
            out.append({
                "label": title.split(",")[0].strip(),
                "sublabel": title if "," in title else (city or "India"),
                "city": city or title.split(",")[0].strip(),
                "place_id": "",
                "lat": round(float(lat), 5) if lat else None,
                "lng": round(float(lng), 5) if lng else None,
                "source": "zomato",
            })
        return out
    except Exception as e:
        print("Zomato location search warning:", e)
        return []

def _geocode_any_indian_place_sync(query: str):
    q = (query or "").strip()
    if not q:
        return None
    ql = q.lower()

    for hub in SERVICEABLE_HUBS:
        haystack = f"{hub['label']} {hub['city']} {hub['pin']} {hub['kw']}".lower()
        if ql == hub["label"].lower() or ql == hub["city"].lower() or ql == hub["pin"]:
            return {"lat": hub["lat"], "lng": hub["lng"], "city": hub["city"]}

    # 1. Swiggy Place Autocomplete -> Resolve exact lat/lng (handles colleges, buildings, short-forms!)
    sw_places = _swiggy_place_autocomplete_sync(q)
    if sw_places and sw_places[0].get("place_id"):
        resolved = _swiggy_resolve_place_id_sync(sw_places[0]["place_id"])
        if resolved:
            return {"lat": resolved["lat"], "lng": resolved["lng"], "city": resolved["city"]}

    # 2. Photon fallback
    try:
        encoded = urllib.parse.quote(q)
        photon_url = f"https://photon.komoot.io/api/?q={encoded}&limit=5&bbox=68.1,6.5,97.4,35.7&lang=en"
        data = _http_get_json(photon_url, timeout=4)
        for feat in data.get("features", []):
            props = feat.get("properties", {})
            if props.get("countrycode", "IN").upper() != "IN":
                continue
            coords = feat.get("geometry", {}).get("coordinates", [])
            if len(coords) >= 2:
                city = _clean_admin_name(
                    props.get("city") or props.get("town") or props.get("county") or props.get("district") or props.get("name") or q
                )
                return {"lat": round(float(coords[1]), 5), "lng": round(float(coords[0]), 5), "city": city}
    except Exception as e:
        print("Geocode Photon error:", e)

    # 3. Nominatim fallback
    try:
        encoded = urllib.parse.quote(q)
        nom_url = f"https://nominatim.openstreetmap.org/search?format=json&countrycodes=in&addressdetails=1&limit=2&q={encoded}"
        data = _http_get_json(nom_url, timeout=4)
        if data:
            addr = data[0].get("address", {})
            city = _clean_admin_name(addr.get("city") or addr.get("town") or addr.get("state_district") or addr.get("county") or q)
            return {"lat": round(float(data[0]["lat"]), 5), "lng": round(float(data[0]["lon"]), 5), "city": city}
    except Exception as e:
        print("Geocode Nominatim error:", e)

    return None

def _search_indian_locations_sync(query: str):
    q = query.strip()
    if len(q) < 2:
        return SERVICEABLE_HUBS[:6]

    results = []
    seen = set()

    def add_item(item):
        key = f"{item['label'].lower()}|{(item.get('sublabel') or '')[:25].lower()}"
        if key not in seen:
            seen.add(key)
            results.append(item)

    # 1. Swiggy Google-backed Place Autocomplete (exact colleges, buildings, short-forms like 'sjchs')
    for it in _swiggy_place_autocomplete_sync(q):
        add_item(it)

    # 2. Zomato Location Search (exact delivery subzones)
    if len(results) < 7:
        for it in _zomato_location_search_sync(q):
            add_item(it)

    # 3. Photon fallback if both returned very few
    if len(results) < 4:
        try:
            encoded = urllib.parse.quote(q)
            photon_url = f"https://photon.komoot.io/api/?q={encoded}&limit=6&bbox=68.1,6.5,97.4,35.7&lang=en"
            data = _http_get_json(photon_url, timeout=4)
            for feat in data.get("features", []):
                props = feat.get("properties", {})
                if props.get("countrycode", "IN").upper() != "IN":
                    continue
                coords = feat.get("geometry", {}).get("coordinates", [])
                if len(coords) < 2:
                    continue
                lng, lat = float(coords[0]), float(coords[1])
                name = _clean_admin_name(props.get("name") or props.get("locality") or props.get("city") or "")
                city = _clean_admin_name(props.get("city") or props.get("town") or props.get("county") or props.get("district") or name)
                state = _clean_admin_name(props.get("state") or "")
                postcode = props.get("postcode") or ""
                if not name:
                    continue
                sub_parts = [p for p in [city if city.lower() != name.lower() else "", state, postcode] if p]
                add_item({
                    "label": name,
                    "sublabel": ", ".join(sub_parts) or "India",
                    "city": city,
                    "place_id": "",
                    "lat": round(lat, 5),
                    "lng": round(lng, 5),
                })
        except Exception as e:
            print("Photon suggest fallback:", e)

    return results[:8]

def _reverse_geocode_sync(lat: float, lng: float):
    try:
        url = f"https://nominatim.openstreetmap.org/reverse?format=json&lat={lat}&lon={lng}&addressdetails=1"
        data = _http_get_json(url, timeout=4)
        addr = data.get("address", {})
        area = _clean_admin_name(
            addr.get("suburb") or addr.get("neighbourhood") or addr.get("village") or addr.get("town") or addr.get("city") or "Current Area"
        )
        city = _clean_admin_name(addr.get("city") or addr.get("town") or addr.get("state_district") or area)
        state = _clean_admin_name(addr.get("state") or "")
        return {
            "label": area,
            "sublabel": ", ".join([p for p in [city, state] if p and p.lower() != area.lower()]) or "India",
            "city": city,
            "lat": round(lat, 5),
            "lng": round(lng, 5),
        }
    except Exception:
        return {"label": "Current Location", "sublabel": "GPS Locked", "city": "", "lat": lat, "lng": lng}

def get_direct_options(dish: str, brand: str, location: str):
    options = []
    seen_urls = set()
    b_norm = _norm(brand)
    d_low = (dish or "").lower().strip()
    is_metro = (location or "").lower().strip() in METRO_QUICK_CITIES

    def add_opt(name, note, url):
        if url and url not in seen_urls:
            seen_urls.add(url)
            options.append({"name": name, "note": note, "url": url})

    if b_norm:
        for b in POPULAR_BRANDS:
            if not b.get("direct_url"):
                continue
            name_norm = _norm(b["name"])
            aliases = [_norm(a) for a in b.get("aliases", [])]
            if b_norm in name_norm or name_norm in b_norm or any(a in b_norm or b_norm in a for a in aliases):
                add_opt(f"{b['name']} Official", "Order directly with zero aggregator markup", b["direct_url"])
                break

    if "pizza" in d_low:
        add_opt("Domino's Pizza Official", "Direct store delivery & official menu prices", "https://www.dominos.co.in/")
        if is_metro:
            add_opt("EatClub (MOJO Pizza)", "Flat member discounts", "https://eatclub.in/")
    elif "burger" in d_low or "tikki" in d_low or "whopper" in d_low:
        if is_metro:
            add_opt("McDelivery Official", "Direct McDonald's menu", "https://www.mcdelivery.co.in/")
            add_opt("Burger King Official", "Direct BK deals", "https://www.burgerking.in/")
    elif "biryani" in d_low or "thali" in d_low or "paratha" in d_low or "meal" in d_low:
        if is_metro:
            add_opt("EatClub (BOX8)", "Direct cloud kitchen deals", "https://eatclub.in/")
            add_opt("Behrouz Biryani Official", "Direct brand offers", "https://www.behrouzbiryani.com/")

    if is_metro and any(w in d_low for w in ["burger", "coffee", "sandwich", "puff", "fries", "samosa", "momo", "shake", "cake", "pizza"]):
        add_opt("Zepto Cafe", "10-min delivery check", f"https://www.zeptonow.com/search?query={urllib.parse.quote(dish)}")

    return options[:3]

def _prune_cache(now: float):
    expired = [k for k, (ts, _) in CACHE.items() if now - ts >= CACHE_TTL]
    for k in expired:
        CACHE.pop(k, None)

@app.get("/")
async def home():
    html_path = os.path.join("static", "index.html")
    if not os.path.exists(html_path):
        return {"message": "Food Compare API is running."}
    return FileResponse(html_path)

@app.get("/api/health")
async def health():
    return {"status": "ok", "cache_entries": len(CACHE)}

@app.get("/api/suggest/location")
async def suggest_location(q: str = Query("", max_length=100)):
    items = await asyncio.to_thread(_search_indian_locations_sync, q)
    return {"suggestions": items}

@app.get("/api/resolve-place")
async def resolve_place(place_id: str = Query(..., max_length=200)):
    info = await asyncio.to_thread(_swiggy_resolve_place_id_sync, place_id)
    if not info:
        raise HTTPException(status_code=404, detail="Could not resolve place coordinates.")
    return info

@app.get("/api/reverse-geocode")
async def reverse_geocode(lat: float, lng: float):
    info = await asyncio.to_thread(_reverse_geocode_sync, lat, lng)
    return info

@app.get("/api/suggest/dish")
async def suggest_dish(q: str = Query("", max_length=80)):
    ql = q.strip().lower()
    if not ql:
        return {"suggestions": POPULAR_DISHES[:6]}
    starts = [d for d in POPULAR_DISHES if d["name"].lower().startswith(ql)]
    contains = [d for d in POPULAR_DISHES if ql in d["name"].lower() or ql in d["tag"].lower()]
    merged, seen = [], set()
    for d in starts + contains:
        if d["name"] not in seen:
            seen.add(d["name"])
            merged.append(d)
    return {"suggestions": merged[:7]}

@app.get("/api/suggest/brand")
async def suggest_brand(q: str = Query("", max_length=80)):
    ql = _norm(q)
    if not ql:
        return {"suggestions": [{"name": b["name"], "tag": b["tag"]} for b in POPULAR_BRANDS[:6]]}
    merged, seen = [], set()
    for b in POPULAR_BRANDS:
        n_norm = _norm(b["name"])
        t_norm = _norm(b["tag"])
        aliases = [_norm(a) for a in b.get("aliases", [])]
        if ql in n_norm or ql in t_norm or any(ql in a for a in aliases):
            if b["name"] not in seen:
                seen.add(b["name"])
                merged.append({"name": b["name"], "tag": b["tag"]})
    return {"suggestions": merged[:7]}

@app.post("/api/compare")
async def compare_prices(request: SearchRequest):
    dish = request.dish.strip()
    brand = request.brand.strip()
    location = _clean_admin_name(request.location.strip())
    area = _clean_admin_name(request.area.strip()) or location

    if not dish or not location:
        raise HTTPException(status_code=400, detail="Dish and delivery area are required.")

    use_lat, use_lng = request.lat, request.lng
    if use_lat is None or use_lng is None or location.lower() == area.lower():
        geo = await asyncio.to_thread(_geocode_any_indian_place_sync, area)
        if geo:
            if use_lat is None or use_lng is None:
                use_lat = geo["lat"]
                use_lng = geo["lng"]
            if geo.get("city"):
                location = geo["city"]

    direct_options = get_direct_options(dish, brand, location)

    if use_lat is None or use_lng is None:
        return {
            "status": "not_serviceable",
            "dish": dish,
            "brand": brand,
            "location": location,
            "area": area,
            "message": f"Could not verify Swiggy or Zomato delivery coverage for {area}.",
            "direct_options": direct_options,
        }

    coord_key = f"{round(use_lat, 3)},{round(use_lng, 3)}"
    cache_key = f"{dish.lower()}|{brand.lower()}|{area.lower()}|{coord_key}"
    now = time.time()
    _prune_cache(now)

    if not request.force_refresh and cache_key in CACHE:
        cached_time, cached_data = CACHE[cache_key]
        if now - cached_time < CACHE_TTL:
            return {**cached_data, "from_cache": True}

    async with SCRAPE_LOCK:
        now = time.time()
        if not request.force_refresh and cache_key in CACHE:
            cached_time, cached_data = CACHE[cache_key]
            if now - cached_time < CACHE_TTL:
                return {**cached_data, "from_cache": True}

        try:
            raw_results = await fetch_all_prices(dish, location, brand, use_lat, use_lng, area)
            matched = calculate_best_deal(raw_results, target_brand=brand)

            if not matched["all_options"]:
                return {
                    "status": "not_serviceable",
                    "dish": dish,
                    "brand": brand,
                    "location": location,
                    "area": area,
                    "message": f"Swiggy and Zomato delivery is not available in {area} right now.",
                    "direct_options": direct_options,
                }

            response_payload = {
                "status": "success",
                "dish": dish,
                "brand": brand,
                "location": location,
                "area": area,
                "best_overall": matched["best_overall"],
                "target_brand_options": matched["target_brand_options"],
                "same_brand_groups": matched["same_brand_groups"],
                "other_options": matched["other_options"],
                "direct_options": direct_options,
                "from_cache": False,
            }

            CACHE[cache_key] = (now, response_payload)
            return response_payload

        except Exception as e:
            raise HTTPException(status_code=500, detail=f"Comparison failed: {str(e)}")
