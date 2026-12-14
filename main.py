from concurrent.futures import ThreadPoolExecutor
from fastapi import FastAPI, HTTPException, Query
from fastapi.middleware.cors import CORSMiddleware
from fastapi.staticfiles import StaticFiles
from fastapi.responses import FileResponse
from pydantic import BaseModel
from typing import Optional
import asyncio
import gzip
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

GOOGLE_MAPS_API_KEY = os.environ.get("GOOGLE_MAPS_API_KEY", "").strip()

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

STARTER_DISHES = [
    {"name": "Margherita Pizza", "tag": "Pizza"},
    {"name": "Crispy Veg Burger", "tag": "Burger"},
    {"name": "McAloo Tikki Burger", "tag": "Burger"},
    {"name": "Paneer Biryani", "tag": "Biryani"},
    {"name": "Chicken Dum Biryani", "tag": "Biryani"},
    {"name": "Masala Dosa", "tag": "South Indian"},
    {"name": "Veg Momos", "tag": "Momos"},
    {"name": "Cold Coffee", "tag": "Beverages"},
]

DIRECT_BRANDS = [
    {"name": "Domino's Pizza", "tag": "Pizza", "aliases": ["dominos", "domino"], "direct_url": "https://www.dominos.co.in/"},
    {"name": "Burger King", "tag": "Burgers", "aliases": ["bk", "burgerking"], "direct_url": "https://www.burgerking.in/"},
    {"name": "McDonald's", "tag": "Burgers", "aliases": ["mcd", "mcdonalds", "mcdelivery"], "direct_url": "https://www.mcdelivery.co.in/"},
    {"name": "Pizza Hut", "tag": "Pizza", "aliases": ["pizzahut"], "direct_url": "https://www.pizzahut.co.in/"},
    {"name": "KFC", "tag": "Burgers & Chicken", "aliases": ["kfc"], "direct_url": "https://online.kfc.co.in/"},
    {"name": "La Pino'z Pizza", "tag": "Pizza", "aliases": ["lapinoz", "lapino"], "direct_url": "https://lapinozpizza.in/"},
    {"name": "Oven Story Pizza", "tag": "Pizza", "aliases": ["ovenstory"], "direct_url": "https://www.ovenstory.in/"},
    {"name": "MOJO Pizza", "tag": "Pizza (EatClub)", "aliases": ["mojo", "mojopizza"], "direct_url": "https://eatclub.in/"},
    {"name": "BOX8", "tag": "Meals (EatClub)", "aliases": ["box8", "eatclub"], "direct_url": "https://eatclub.in/"},
    {"name": "Behrouz Biryani", "tag": "Biryani", "aliases": ["behrouz"], "direct_url": "https://www.behrouzbiryani.com/"},
    {"name": "Biryani By Kilo", "tag": "Biryani", "aliases": ["bbk", "biryanibykilo"], "direct_url": "https://biryanibykilo.com/"},
    {"name": "Theobroma", "tag": "Bakery", "aliases": ["theobroma"], "direct_url": "https://theobroma.in/"},
]

QUICK_HUBS = [
    {"label": "CSMT (Fort)", "sublabel": "Mumbai, Maharashtra · 400001", "city": "Mumbai", "lat": 18.9398, "lng": 72.8355},
    {"label": "Bandra West", "sublabel": "Mumbai, Maharashtra · 400050", "city": "Mumbai", "lat": 19.0596, "lng": 72.8295},
    {"label": "Connaught Place", "sublabel": "New Delhi, Delhi · 110001", "city": "Delhi", "lat": 28.6315, "lng": 77.2167},
    {"label": "Koramangala", "sublabel": "Bengaluru, Karnataka · 560034", "city": "Bengaluru", "lat": 12.9352, "lng": 77.6245},
    {"label": "Vesu", "sublabel": "Surat, Gujarat · 395007", "city": "Surat", "lat": 21.1418, "lng": 72.7709},
    {"label": "Palghar West", "sublabel": "Palghar, Maharashtra · 401404", "city": "Palghar", "lat": 19.6967, "lng": 72.7699},
]

# Cities where quick-commerce (Zepto Cafe) & cloud kitchens (EatClub) actually operate
METRO_QUICK_CITIES = {
    "mumbai", "thane", "navi mumbai", "pune", "delhi", "new delhi",
    "gurugram", "gurgaon", "noida", "ghaziabad", "faridabad",
    "bengaluru", "bangalore", "hyderabad", "chennai", "kolkata",
    "ahmedabad", "surat", "jaipur", "chandigarh", "indore", "lucknow",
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
    t = re.sub(r"\b(City District|Suburban District|District|Taluka|Tehsil|Division|Metropolitan)\b", "", text or "", flags=re.I)
    return re.sub(r"\s+", " ", t).strip(" ,")


def _http_get_json(url: str, timeout: int = 4, extra_headers: dict = None):
    headers = {
        "User-Agent": BROWSER_UA,
        "Accept": "application/json, text/plain, */*",
        "Accept-Encoding": "gzip",
    }
    if extra_headers:
        headers.update(extra_headers)
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read()
        if resp.headers.get("Content-Encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        return json.loads(raw.decode("utf-8", errors="ignore"))


# ---------- LIVE SWIGGY AUTOCOMPLETE FOR ANY INDIAN DISH OR BRAND ----------
def _swiggy_live_suggest_sync(query: str, kind: str = "dish", lat: float = 19.0760, lng: float = 72.8777):
    try:
        url = (
            f"https://www.swiggy.com/dapi/restaurants/search/suggest"
            f"?lat={lat}&lng={lng}&str={urllib.parse.quote(query)}&trackingId=null&includeIMItem=true"
        )
        data = _http_get_json(
            url,
            timeout=2.5,
            extra_headers={
                "Referer": "https://www.swiggy.com/search",
                "x-requested-with": "XMLHttpRequest",
            },
        )
        suggestions = (data.get("data") or {}).get("suggestions") or []
        out = []
        seen = set()
        for s in suggestions:
            text = (s.get("text") or "").strip()
            stype = (s.get("type") or "").upper()
            tag = (s.get("tagToDisplay") or s.get("subCategory") or "").strip()
            if not text or text.lower() in seen:
                continue
            if kind == "dish" and stype in ("DISH", "CUISINE"):
                seen.add(text.lower())
                out.append({"name": text, "tag": tag or "Dish"})
            elif kind == "brand" and stype == "RESTAURANT":
                seen.add(text.lower())
                out.append({"name": text, "tag": tag or "Restaurant"})
            if len(out) >= 7:
                break
        return out
    except Exception:
        return []


# ---------- GOOGLE PLACES API (NEW) - ACCURATE CITY + SUBLOCALITY ----------
def _google_places_autocomplete_sync(query: str):
    if not GOOGLE_MAPS_API_KEY:
        return []
    try:
        url = "https://places.googleapis.com/v1/places:autocomplete"
        payload = json.dumps({
            "input": query,
            "includedRegionCodes": ["in"],
        }).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            method="POST",
            headers={
                "Content-Type": "application/json",
                "X-Goog-Api-Key": GOOGLE_MAPS_API_KEY,
            },
        )
        with urllib.request.urlopen(req, timeout=4) as resp:
            data = json.loads(resp.read().decode("utf-8"))

        out = []
        for s in data.get("suggestions") or []:
            pred = s.get("placePrediction") or {}
            place_id = pred.get("placeId") or ""
            sf = pred.get("structuredFormat") or {}
            main_text = (sf.get("mainText") or {}).get("text") or (pred.get("text") or {}).get("text", "").split(",")[0]
            sec_text = (sf.get("secondaryText") or {}).get("text") or ""
            if not main_text or not place_id:
                continue
            out.append({
                "label": main_text.strip(),
                "sublabel": sec_text.strip() or "India",
                "city": "",
                "place_id": place_id,
                "magic_key": "",
                "lat": None,
                "lng": None,
                "source": "google",
            })
        return out[:6]
    except Exception as e:
        print("Google Places Autocomplete warning:", e)
        return []


def _google_place_details_sync(place_id: str):
    if not GOOGLE_MAPS_API_KEY or not place_id:
        return None
    try:
        url = f"https://places.googleapis.com/v1/places/{urllib.parse.quote(place_id)}"
        req = urllib.request.Request(
            url,
            headers={
                "X-Goog-Api-Key": GOOGLE_MAPS_API_KEY,
                "X-Goog-FieldMask": "id,displayName,formattedAddress,location,addressComponents",
            },
        )
        with urllib.request.urlopen(req, timeout=4) as resp:
            data = json.loads(resp.read().decode("utf-8"))

        loc = data.get("location") or {}
        lat, lng = loc.get("latitude"), loc.get("longitude")
        if lat is None or lng is None:
            return None

        locality = ""
        admin_l3 = ""
        admin_l2 = ""
        sublocality = ""
        neighborhood = ""

        for comp in data.get("addressComponents") or []:
            types = comp.get("types") or []
            long_txt = _clean_admin_name(comp.get("longText") or "")
            if not long_txt:
                continue
            if "locality" in types and not locality:
                locality = long_txt
            elif "administrative_area_level_3" in types and not admin_l3:
                admin_l3 = long_txt
            elif "administrative_area_level_2" in types and not admin_l2:
                admin_l2 = long_txt
            elif "sublocality_level_1" in types and not sublocality:
                sublocality = long_txt
            elif "sublocality" in types and not sublocality:
                sublocality = long_txt
            elif ("sublocality_level_2" in types or "neighborhood" in types) and not neighborhood:
                neighborhood = long_txt

        lat_f, lng_f = round(float(lat), 5), round(float(lng), 5)
        # Always prefer true city/town (locality -> taluka -> district), never a housing society
        final_city = locality or admin_l3 or admin_l2 or sublocality
        display_name = ((data.get("displayName") or {}).get("text") or "").strip()
        formatted = (data.get("formattedAddress") or "").strip()

        primary = display_name or sublocality or formatted.split(",")[0].strip()
        area_tag = sublocality or neighborhood
        if area_tag and area_tag.lower() not in primary.lower() and area_tag.lower() != (final_city or "").lower():
            label = f"{primary}, {area_tag}"
        else:
            label = primary

        return {
            "label": label,
            "sublabel": formatted,
            "city": final_city or primary,
            "lat": lat_f,
            "lng": lng_f,
        }
    except Exception as e:
        print("Google Place Details warning:", e)
        return None


# ---------- FALLBACKS (ZOMATO + ARCGIS + OSM) ----------
def _arcgis_india_suggest_sync(query: str):
    try:
        url = (
            "https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/suggest"
            f"?f=json&countryCode=IND&maxSuggestions=5&text={urllib.parse.quote(query)}"
        )
        data = _http_get_json(url, timeout=4)
        out = []
        for s in data.get("suggestions") or []:
            full_text = (s.get("text") or "").strip()
            magic_key = s.get("magicKey") or ""
            if not full_text:
                continue
            parts = [p.strip() for p in full_text.split(",") if p.strip() and p.strip().upper() != "IND"]
            main = parts[0] if parts else full_text
            sub = ", ".join(parts[1:]) if len(parts) > 1 else "India"
            out.append({
                "label": main,
                "sublabel": sub,
                "city": _clean_admin_name(parts[-2] if len(parts) >= 2 else main),
                "place_id": "",
                "magic_key": magic_key,
                "full_text": full_text,
                "lat": None,
                "lng": None,
                "source": "arcgis",
            })
        return out
    except Exception:
        return []


def _arcgis_resolve_sync(text: str, magic_key: str = ""):
    try:
        params = f"f=json&countryCode=IND&outFields=City,Nbrhd,District,Region,Postal,Place_addr,PlaceName&maxLocations=1&SingleLine={urllib.parse.quote(text)}"
        if magic_key:
            params += f"&magicKey={urllib.parse.quote(magic_key)}"
        url = f"https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/findAddressCandidates?{params}"
        data = _http_get_json(url, timeout=4)
        cands = data.get("candidates") or []
        if not cands:
            return None
        best = cands[0]
        loc = best.get("location") or {}
        attrs = best.get("attributes") or {}
        lat, lng = loc.get("y"), loc.get("x")
        if lat is None or lng is None:
            return None
        lat_f, lng_f = round(float(lat), 5), round(float(lng), 5)
        city = _clean_admin_name(attrs.get("City") or attrs.get("District") or text.split(",")[0])
        nbrhd = _clean_admin_name(attrs.get("Nbrhd") or "")
        place_name = (attrs.get("PlaceName") or text.split(",")[0]).strip()
        label = f"{place_name}, {nbrhd}" if nbrhd and nbrhd.lower() not in place_name.lower() and nbrhd.lower() != city.lower() else place_name
        place_addr = (attrs.get("Place_addr") or best.get("address") or text).strip()
        return {
            "label": label,
            "sublabel": place_addr,
            "city": city or place_name,
            "lat": lat_f,
            "lng": lng_f,
        }
    except Exception:
        return None


def _zomato_location_search_sync(query: str):
    try:
        url = f"https://www.zomato.com/webroutes/location/search?q={urllib.parse.quote(query)}"
        r = curl_requests.get(
            url,
            impersonate="chrome",
            headers={
                "Accept": "application/json, text/plain, */*",
                "Referer": "https://www.zomato.com/",
                "x-requested-with": "XMLHttpRequest",
            },
            timeout=4,
        )
        if r.status_code != 200:
            return []
        data = r.json()
        out = []
        for s in (data.get("locationSuggestions") or data.get("suggestions") or [])[:4]:
            title = (s.get("title") or s.get("name") or "").strip()
            city = _clean_admin_name(s.get("city_name") or "")
            lat = s.get("latitude") or s.get("lat")
            lng = s.get("longitude") or s.get("lng")
            if not title:
                continue
            lat_f = round(float(lat), 5) if lat else None
            lng_f = round(float(lng), 5) if lng else None
            out.append({
                "label": title.split(",")[0].strip(),
                "sublabel": title if "," in title else (city or "India"),
                "city": city or title.split(",")[0].strip(),
                "place_id": "",
                "magic_key": "",
                "lat": lat_f,
                "lng": lng_f,
                "source": "zomato",
            })
        return out
    except Exception:
        return []


def _geocode_any_indian_place_sync(query: str):
    q = (query or "").strip()
    if not q:
        return None

    g_places = _google_places_autocomplete_sync(q)
    if g_places and g_places[0].get("place_id"):
        resolved = _google_place_details_sync(g_places[0]["place_id"])
        if resolved:
            return {"lat": resolved["lat"], "lng": resolved["lng"], "city": resolved["city"], "area": resolved["label"]}

    arc = _arcgis_resolve_sync(q)
    if arc:
        return {"lat": arc["lat"], "lng": arc["lng"], "city": arc["city"], "area": arc["label"]}

    try:
        encoded = urllib.parse.quote(q)
        nom_url = f"https://nominatim.openstreetmap.org/search?format=json&countrycodes=in&addressdetails=1&limit=2&q={encoded}"
        data = _http_get_json(nom_url, timeout=4)
        if data:
            addr = data[0].get("address", {})
            lat_f, lng_f = round(float(data[0]["lat"]), 5), round(float(data[0]["lon"]), 5)
            city = _clean_admin_name(addr.get("city") or addr.get("town") or addr.get("state_district") or addr.get("county") or q)
            suburb = _clean_admin_name(addr.get("suburb") or addr.get("neighbourhood") or "")
            return {"lat": lat_f, "lng": lng_f, "city": city, "area": suburb or q}
    except Exception as e:
        print("Geocode Nominatim error:", e)

    return None


def _search_indian_locations_sync(query: str):
    q = query.strip()
    if len(q) < 2:
        return QUICK_HUBS[:6]

    results = []
    seen = set()

    def add_item(item):
        key = f"{item['label'].lower()}|{(item.get('sublabel') or '')[:28].lower()}"
        if key not in seen:
            seen.add(key)
            results.append(item)

    with ThreadPoolExecutor(max_workers=3) as pool:
        f_google = pool.submit(_google_places_autocomplete_sync, q)
        f_zm = pool.submit(_zomato_location_search_sync, q)
        f_arc = pool.submit(_arcgis_india_suggest_sync, q)

        for it in f_google.result():
            add_item(it)
        if len(results) < 5:
            for it in f_zm.result():
                add_item(it)
        if len(results) < 3:
            for it in f_arc.result():
                add_item(it)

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


def get_direct_options(dish: str, brand: str, location: str = "", area: str = ""):
    options = []
    seen_urls = set()
    b_norm = _norm(brand)
    d_low = (dish or "").lower().strip()
    loc_combined = f"{location} {area}".lower()
    is_metro = any(re.search(rf"\b{re.escape(mc)}\b", loc_combined) for mc in METRO_QUICK_CITIES)

    def add_opt(name, note, url):
        if url and url not in seen_urls:
            seen_urls.add(url)
            options.append({"name": name, "note": note, "url": url})

    if b_norm:
        for b in DIRECT_BRANDS:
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
    elif "biryani" in d_low or "thali" in d_low or "paratha" in d_low:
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
    return {"status": "ok", "google_places": bool(GOOGLE_MAPS_API_KEY), "cache_entries": len(CACHE)}


@app.get("/api/suggest/location")
async def suggest_location(q: str = Query("", max_length=100)):
    items = await asyncio.to_thread(_search_indian_locations_sync, q)
    return {"suggestions": items}


@app.get("/api/resolve-place")
async def resolve_place(
    place_id: str = Query("", max_length=200),
    text: str = Query("", max_length=200),
    magic_key: str = Query("", max_length=300),
):
    if place_id:
        info = await asyncio.to_thread(_google_place_details_sync, place_id)
        if info:
            return info
    if text:
        info = await asyncio.to_thread(_arcgis_resolve_sync, text, magic_key)
        if info:
            return info
    raise HTTPException(status_code=404, detail="Could not resolve place coordinates.")


@app.get("/api/reverse-geocode")
async def reverse_geocode(lat: float, lng: float):
    info = await asyncio.to_thread(_reverse_geocode_sync, lat, lng)
    return info


@app.get("/api/suggest/dish")
async def suggest_dish(
    q: str = Query("", max_length=80),
    lat: Optional[float] = None,
    lng: Optional[float] = None,
):
    ql = q.strip().lower()
    if not ql:
        return {"suggestions": STARTER_DISHES[:7]}

    live = []
    if len(ql) >= 2:
        live = await asyncio.to_thread(
            _swiggy_live_suggest_sync, q.strip(), "dish", lat or 19.0760, lng or 72.8777
        )

    local = [d for d in STARTER_DISHES if ql in d["name"].lower() or ql in d["tag"].lower()]
    merged, seen = [], set()
    for d in live + local:
        key = d["name"].lower()
        if key not in seen:
            seen.add(key)
            merged.append(d)
    return {"suggestions": merged[:8]}


@app.get("/api/suggest/brand")
async def suggest_brand(
    q: str = Query("", max_length=80),
    lat: Optional[float] = None,
    lng: Optional[float] = None,
):
    ql = _norm(q)
    if not ql:
        return {"suggestions": [{"name": b["name"], "tag": b["tag"]} for b in DIRECT_BRANDS[:7]]}

    live = []
    if len(q.strip()) >= 2:
        live = await asyncio.to_thread(
            _swiggy_live_suggest_sync, q.strip(), "brand", lat or 19.0760, lng or 72.8777
        )

    local = []
    for b in DIRECT_BRANDS:
        n_norm = _norm(b["name"])
        t_norm = _norm(b["tag"])
        aliases = [_norm(a) for a in b.get("aliases", [])]
        if ql in n_norm or ql in t_norm or any(ql in a for a in aliases):
            local.append({"name": b["name"], "tag": b["tag"]})

    merged, seen = [], set()
    for b in live + local:
        key = b["name"].lower()
        if key not in seen:
            seen.add(key)
            merged.append(b)
    return {"suggestions": merged[:8]}


@app.post("/api/compare")
async def compare_prices(request: SearchRequest):
    dish = request.dish.strip()
    brand = request.brand.strip()
    location = _clean_admin_name(request.location.strip())
    area = _clean_admin_name(request.area.strip()) or location

    if not dish or not location:
        raise HTTPException(status_code=400, detail="Dish and delivery area are required.")

    use_lat, use_lng = request.lat, request.lng
    if use_lat is None or use_lng is None:
        geo = await asyncio.to_thread(_geocode_any_indian_place_sync, area)
        if geo:
            use_lat = geo["lat"]
            use_lng = geo["lng"]
            if geo.get("city"):
                location = geo["city"]
            if geo.get("area") and geo["area"].lower() not in area.lower():
                area = geo["area"]

    direct_options = get_direct_options(dish, brand, location, area)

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
