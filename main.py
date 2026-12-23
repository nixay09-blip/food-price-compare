import asyncio
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from difflib import SequenceMatcher
from typing import Optional

from fastapi import FastAPI, HTTPException
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel

try:
    from curl_cffi import requests as curl_requests
except ImportError:
    curl_requests = None

from matcher import brands_are_same, canonical_brand_key, strip_locality_tag
from scraper import clean_name, fetch_all_prices

app = FastAPI(title="FOOD COMPARE API")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

if os.path.isdir("static"):
    app.mount("/static", StaticFiles(directory="static"), name="static")

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

SWIGGY_ORIGIN = "https://www.swiggy.com"
SWIGGY_REFERER = f"{SWIGGY_ORIGIN}/"

SWIGGY_HEADERS = {
    "User-Agent": BROWSER_UA,
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-IN,en;q=0.9",
    "Accept-Encoding": "gzip",
    "Referer": SWIGGY_REFERER,
    "Origin": SWIGGY_ORIGIN,
    "x-requested-with": "XMLHttpRequest",
}

NON_ACRONYM_WORDS = {
    "in", "at", "to", "on", "of", "by", "my", "no", "the", "and", "for",
    "new", "old", "near", "opp", "road", "marg", "lane", "main", "west",
    "east", "north", "south", "upper", "lower", "sector", "phase", "block",
    "plot", "shop", "flat", "city", "town", "area", "mall", "park", "gate",
    "hotel", "tower", "plaza", "nagar", "vihar", "wadi", "pada", "chowk",
}

SWIGGY_DEFAULT_DELIVERY = 39.0
ZOMATO_DEFAULT_DELIVERY = 35.0
SWIGGY_DEFAULT_PLATFORM = 12.0
ZOMATO_DEFAULT_PLATFORM = 14.99
DEFAULT_PACKAGING = 10.0

COMPARE_CACHE = {}
CACHE_TTL_SECONDS = 600
_AI_CACHE = {}
_AI_CACHE_TTL = 1800
_SWIGGY_COOKIE_CACHE = {"cookies": {}, "ts": 0.0}
_SWIGGY_PLACE_COOLDOWN_UNTIL = 0.0
_SWIGGY_ACTIVE_PLACE_PATH = ""
_GP_COOLDOWN_UNTIL = 0.0
_GEMINI_MODELS_CACHE = {"models": [], "ts": 0.0}


class CompareRequest(BaseModel):
    dish: str
    brand: Optional[str] = ""
    location: str
    area: Optional[str] = ""
    lat: Optional[float] = None
    lng: Optional[float] = None
    force_refresh: Optional[bool] = False


def _get_places_api_key() -> str:
    return (
        os.getenv("GOOGLE_PLACES_API_KEY", "").strip()
        or os.getenv("GOOGLE_MAPS_API_KEY", "").strip()
    )


def _read_http_error(err: urllib.error.HTTPError) -> str:
    try:
        raw = err.read().decode("utf-8", errors="ignore")
        return re.sub(r"\s+", " ", raw).strip()[:200]
    except Exception:
        return ""


def _decode_resp_bytes(resp) -> str:
    raw_bytes = resp.read()
    if resp.headers.get("Content-Encoding", "").lower() == "gzip" or raw_bytes[:2] == b"\x1f\x8b":
        raw_bytes = gzip.decompress(raw_bytes)
    return raw_bytes.decode("utf-8", errors="ignore").strip()


def _http_get_json(url: str, headers: Optional[dict] = None, timeout: float = 3.0) -> Optional[dict]:
    req_headers = {
        "User-Agent": BROWSER_UA,
        "Accept": "application/json, text/plain, */*",
        "Accept-Encoding": "gzip",
    }
    if headers:
        req_headers.update(headers)
    try:
        req = urllib.request.Request(url, headers=req_headers)
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = _decode_resp_bytes(resp)
            if raw.startswith("{") or raw.startswith("["):
                return json.loads(raw)
    except urllib.error.HTTPError as e:
        print(f"HTTP {e.code} ({url[:70]}): {_read_http_error(e)}")
    except Exception as e:
        print(f"HTTP GET warning ({url[:70]}): {e}")
    return None


def _extract_city_from_parts(parts: list, fallback: str) -> str:
    non_pin = [p for p in parts if not re.fullmatch(r"\d{6}", p)]
    if len(non_pin) >= 2:
        return non_pin[-2]
    return non_pin[0] if non_pin else fallback


# ---------------- GOOGLE PLACES API (NEW) ----------------
def _google_places_new_search_text_sync(query: str, api_key: str) -> list:
    url = "https://places.googleapis.com/v1/places:searchText"
    payload = json.dumps({
        "textQuery": query,
        "regionCode": "IN",
        "languageCode": "en",
        "maxResultCount": 5,
    }).encode("utf-8")
    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
        "X-Goog-Api-Key": api_key,
        "X-Goog-FieldMask": "places.id,places.displayName,places.formattedAddress,places.location",
    }
    try:
        req = urllib.request.Request(url, data=payload, headers=headers, method="POST")
        with urllib.request.urlopen(req, timeout=2.8) as resp:
            raw = _decode_resp_bytes(resp)
            data = json.loads(raw) if raw.startswith("{") else {}
    except urllib.error.HTTPError as e:
        print(f"Google Places TextSearch HTTP {e.code}: {_read_http_error(e)}")
        return []
    except Exception as e:
        print(f"Google Places TextSearch warning: {e}")
        return []

    out = []
    for p in (data.get("places") or [])[:5]:
        main = ((p.get("displayName") or {}).get("text") or "").strip()
        full_text = (p.get("formattedAddress") or "").strip()
        if not main:
            continue
        parts = [x.strip() for x in full_text.split(",") if x.strip() and x.strip().lower() != "india"]
        city = _extract_city_from_parts(parts, main)
        loc = p.get("location") or {}
        lat_v, lng_v = loc.get("latitude"), loc.get("longitude")
        out.append({
            "label": main,
            "sublabel": full_text or "India",
            "city": city,
            "place_id": (p.get("id") or "").strip(),
            "magic_key": "",
            "full_text": f"{main}, {full_text}" if full_text else main,
            "lat": round(float(lat_v), 5) if lat_v is not None else None,
            "lng": round(float(lng_v), 5) if lng_v is not None else None,
        })
    return out


def _google_places_new_suggest_sync(query: str, api_key: str) -> Optional[list]:
    global _GP_COOLDOWN_UNTIL
    url = "https://places.googleapis.com/v1/places:autocomplete"
    payload = json.dumps({
        "input": query,
        "includedRegionCodes": ["IN"],
        "languageCode": "en",
    }).encode("utf-8")
    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
        "X-Goog-Api-Key": api_key,
        "X-Goog-FieldMask": (
            "suggestions.placePrediction.placeId,"
            "suggestions.placePrediction.text.text,"
            "suggestions.placePrediction.structuredFormat.mainText.text,"
            "suggestions.placePrediction.structuredFormat.secondaryText.text"
        ),
    }
    try:
        req = urllib.request.Request(url, data=payload, headers=headers, method="POST")
        with urllib.request.urlopen(req, timeout=2.8) as resp:
            raw = _decode_resp_bytes(resp)
            data = json.loads(raw) if raw.startswith("{") else {}
    except urllib.error.HTTPError as e:
        err_body = _read_http_error(e)
        cooldown = 600 if e.code == 429 else 300
        _GP_COOLDOWN_UNTIL = time.time() + cooldown
        print(f"Google Places (New) HTTP {e.code}: {err_body} — cooldown {cooldown // 60} min")
        return None
    except Exception as e:
        print(f"Google Places (New) warning: {e}")
        return None

    out = []
    for s in (data.get("suggestions") or [])[:6]:
        pred = s.get("placePrediction") or {}
        place_id = (pred.get("placeId") or "").strip()
        full_text = ((pred.get("text") or {}).get("text") or "").strip()
        sf = pred.get("structuredFormat") or {}
        main = ((sf.get("mainText") or {}).get("text") or (full_text.split(",")[0] if full_text else "")).strip()
        sub = ((sf.get("secondaryText") or {}).get("text") or "India").strip()
        if not main:
            continue
        parts = [
            p.strip()
            for p in (full_text or f"{main}, {sub}").split(",")
            if p.strip() and p.strip().lower() != "india"
        ]
        city = _extract_city_from_parts(parts, main)
        out.append({
            "label": main,
            "sublabel": sub,
            "city": city,
            "place_id": place_id,
            "magic_key": "",
            "full_text": full_text or f"{main}, {sub}",
            "lat": None,
            "lng": None,
        })

    q_words = [w for w in re.sub(r"[^a-z0-9\s]", " ", query.lower()).split() if len(w) >= 3]
    need_text_search = (not out) or (
        len(q_words) >= 2 and not any(q_words[-1] in (x["full_text"] or "").lower() for x in out)
    )
    if need_text_search and len(query.strip()) >= 3:
        text_res = _google_places_new_search_text_sync(query, api_key)
        if text_res:
            merged, seen = [], set()
            for item in (text_res + out):
                k = item["place_id"] or item["full_text"].lower()
                if k not in seen:
                    seen.add(k)
                    merged.append(item)
            return merged[:6]

    return out


def _google_places_new_details_sync(place_id: str, text: str, api_key: str) -> Optional[dict]:
    if not place_id:
        return None
    url = f"https://places.googleapis.com/v1/places/{urllib.parse.quote(place_id, safe='')}"
    headers = {
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
        "X-Goog-Api-Key": api_key,
        "X-Goog-FieldMask": "id,displayName,formattedAddress,location,addressComponents",
    }
    try:
        req = urllib.request.Request(url, headers=headers, method="GET")
        with urllib.request.urlopen(req, timeout=3.2) as resp:
            raw = _decode_resp_bytes(resp)
            res = json.loads(raw) if raw.startswith("{") else {}
    except urllib.error.HTTPError as e:
        print(f"Google Places Details (New) HTTP {e.code}: {_read_http_error(e)}")
        return None
    except Exception as e:
        print(f"Google Places Details (New) warning: {e}")
        return None

    loc = res.get("location") or {}
    lat_v = loc.get("latitude")
    lng_v = loc.get("longitude")
    if lat_v is None or lng_v is None:
        return None

    city = ""
    for comp in res.get("addressComponents") or []:
        types = comp.get("types") or []
        if "locality" in types or "administrative_area_level_2" in types:
            city = (comp.get("longText") or comp.get("shortText") or "").strip()
            break

    disp_name = ((res.get("displayName") or {}).get("text") or "").strip()
    label = disp_name or (text.split(",")[0].strip() if text else city or "Selected Location")
    formatted = (res.get("formattedAddress") or text).strip()
    return {
        "label": label,
        "sublabel": formatted,
        "city": city or label,
        "lat": round(float(lat_v), 5),
        "lng": round(float(lng_v), 5),
    }


def _get_swiggy_cookies() -> dict:
    now = time.time()
    if _SWIGGY_COOKIE_CACHE["cookies"] and (now - _SWIGGY_COOKIE_CACHE["ts"] < 900):
        return _SWIGGY_COOKIE_CACHE["cookies"]
    if curl_requests is None:
        return {}
    try:
        r = curl_requests.get(SWIGGY_REFERER, impersonate="chrome", timeout=2.5)
        cookies = dict(r.cookies)
        if cookies:
            _SWIGGY_COOKIE_CACHE["cookies"] = cookies
            _SWIGGY_COOKIE_CACHE["ts"] = now
        return cookies
    except Exception as e:
        print(f"Swiggy cookie warmup warning: {e}")
        return {}


def _swiggy_get_json(url: str, timeout: float = 2.5) -> tuple:
    """Returns (parsed_json_or_None, status_code)."""
    if curl_requests is not None:
        cookies = _get_swiggy_cookies()
        try:
            r = curl_requests.get(
                url,
                headers={
                    "Accept": "application/json, text/plain, */*",
                    "Accept-Language": "en-IN,en;q=0.9",
                    "Referer": SWIGGY_REFERER,
                    "Origin": SWIGGY_ORIGIN,
                    "x-requested-with": "XMLHttpRequest",
                },
                cookies=cookies,
                impersonate="chrome",
                timeout=timeout,
            )
            txt = (r.text or "").strip()
            if r.status_code == 200 and txt.startswith("{"):
                return json.loads(txt), 200
            snippet = re.sub(r"\s+", " ", txt)[:120]
            print(f"Swiggy API status={r.status_code} path={urllib.parse.urlparse(url).path} body={snippet}")
            return None, r.status_code
        except Exception as e:
            print(f"Swiggy curl_cffi error ({url[:70]}): {e}")

    try:
        req = urllib.request.Request(url, headers=SWIGGY_HEADERS)
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = _decode_resp_bytes(resp)
            if raw.startswith("{"):
                return json.loads(raw), 200
            return None, resp.status
    except urllib.error.HTTPError as e:
        print(f"Swiggy urllib HTTP {e.code} path={urllib.parse.urlparse(url).path}: {_read_http_error(e)[:120]}")
        return None, e.code
    except Exception as e:
        print(f"Swiggy urllib error ({url[:70]}): {e}")
        return None, 0


def _discover_gemini_models(api_key: str) -> list:
    now = time.time()
    if _GEMINI_MODELS_CACHE["models"] and (now - _GEMINI_MODELS_CACHE["ts"] < 21600):
        return _GEMINI_MODELS_CACHE["models"]

    url = f"https://generativelanguage.googleapis.com/v1beta/models?key={api_key}"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": BROWSER_UA, "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=3.0) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="ignore"))
    except urllib.error.HTTPError as e:
        print(f"Gemini ListModels HTTP {e.code}: {_read_http_error(e)}")
        return []
    except Exception as e:
        print(f"Gemini ListModels error: {e}")
        return []

    banned = (
        "embedding", "tts", "audio", "image", "imagen", "veo", "live",
        "aqa", "robotics", "computer-use", "learnlm", "deep-research", "gemma", "nano",
    )
    ranked = []
    for m in data.get("models") or []:
        name = (m.get("name") or "").strip()
        methods = m.get("supportedGenerationMethods") or []
        if not name or "generateContent" not in methods:
            continue
        low = name.lower()
        if any(b in low for b in banned):
            continue
        has_lite = 1 if "lite" in low else 0
        has_flash = 1 if "flash" in low else 0
        not_exp = 1 if ("-exp" not in low and "preview" not in low) else 0
        ver_match = re.search(r"gemini-(\d+(?:\.\d+)?)", low)
        ver = float(ver_match.group(1)) if ver_match else 0.0
        ranked.append(((has_lite, has_flash, not_exp, ver), name))

    ranked.sort(key=lambda x: x[0], reverse=True)
    models = [name for _, name in ranked[:6]]
    if models:
        _GEMINI_MODELS_CACHE["models"] = models
        _GEMINI_MODELS_CACHE["ts"] = now
        print(f"Gemini active models discovered (fastest first): {models}")
    return models


def _parse_json_list_from_gemini_resp(raw: dict, max_items: int) -> list:
    cands = raw.get("candidates") or []
    if not cands:
        return []
    parts = (cands[0].get("content") or {}).get("parts") or []
    txt = "".join(p.get("text", "") for p in parts if not p.get("thought")).strip()
    if not txt:
        txt = "".join(p.get("text", "") for p in parts).strip()
    txt = re.sub(r"^```(?:json)?\s*|\s*```$", "", txt, flags=re.I | re.S).strip()
    m = re.search(r"\[.*?\]", txt, flags=re.S)
    if not m:
        return []
    parsed = json.loads(m.group(0))
    out = []
    for item in parsed:
        s = clean_name(str(item))
        if s and s not in out:
            out.append(s)
    return out[:max_items]


def _call_gemini_json_list(prompt: str, max_items: int = 5, timeout: float = 2.6, cache_key: str = "") -> tuple:
    now = time.time()
    if cache_key and cache_key in _AI_CACHE:
        ts, cached_vals = _AI_CACHE[cache_key]
        if now - ts < _AI_CACHE_TTL:
            return cached_vals, True

    api_key = os.getenv("GEMINI_API_KEY", "").strip()
    if not api_key:
        print("Gemini skipped: GEMINI_API_KEY not set")
        return [], False

    models = _discover_gemini_models(api_key)
    if not models:
        return [], False

    payload = json.dumps({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"temperature": 0.1, "maxOutputTokens": 300},
    }).encode("utf-8")

    for model_name in models[:3]:
        model_path = model_name if model_name.startswith("models/") else f"models/{model_name}"
        url = f"https://generativelanguage.googleapis.com/v1beta/{model_path}:generateContent?key={api_key}"
        try:
            req = urllib.request.Request(
                url,
                data=payload,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            t0 = time.time()
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = json.loads(resp.read().decode("utf-8", errors="ignore"))
                ms = int((time.time() - t0) * 1000)
                out = _parse_json_list_from_gemini_resp(raw, max_items)
                print(f"Gemini ({model_name}) OK in {ms}ms -> {len(out)} items")
                if cache_key and out:
                    _AI_CACHE[cache_key] = (time.time(), out)
                return out, False
        except urllib.error.HTTPError as e:
            print(f"Gemini ({model_name}) HTTP {e.code}: {_read_http_error(e)}")
            if e.code == 404:
                _GEMINI_MODELS_CACHE["ts"] = 0.0
            continue
        except Exception as e:
            print(f"Gemini ({model_name}) stopped: {e}")
            break
    return [], False


def _parse_swiggy_places(data: Optional[dict]) -> list:
    raw_list = (data or {}).get("data")
    if not isinstance(raw_list, list) or not raw_list:
        return []

    out = []
    for item in raw_list[:8]:
        desc = (item.get("description") or "").strip()
        if not desc:
            continue
        sf = item.get("structured_formatting") or {}
        parts = [p.strip() for p in desc.split(",") if p.strip() and p.strip().lower() != "india"]
        non_pin = [p for p in parts if not re.fullmatch(r"\d{6}", p)]
        main = (sf.get("main_text") or (non_pin[0] if non_pin else desc)).strip()
        sub = (sf.get("secondary_text") or (", ".join(parts[1:]) if len(parts) > 1 else "India")).strip()
        terms = [t.get("value", "").strip() for t in (item.get("terms") or []) if t.get("value")]
        terms_clean = [t for t in terms if t.lower() != "india" and not re.fullmatch(r"\d{6}", t)]
        if len(terms_clean) >= 2:
            city = terms_clean[-2]
        elif len(non_pin) >= 2:
            city = non_pin[-2]
        else:
            city = main

        out.append({
            "label": main,
            "sublabel": sub,
            "city": city,
            "place_id": item.get("place_id") or "",
            "magic_key": "",
            "full_text": desc,
            "lat": None,
            "lng": None,
        })
    return out


def _swiggy_place_suggest_sync(query: str) -> list:
    global _SWIGGY_PLACE_COOLDOWN_UNTIL, _SWIGGY_ACTIVE_PLACE_PATH
    if time.time() < _SWIGGY_PLACE_COOLDOWN_UNTIL:
        return []

    enc_q = urllib.parse.quote(query)
    if _SWIGGY_ACTIVE_PLACE_PATH:
        paths = [_SWIGGY_ACTIVE_PLACE_PATH]
    else:
        paths = [
            f"/dapi/misc/place-autocomplete?input={enc_q}",
            f"/mapi/misc/place-autocomplete?input={enc_q}",
        ]

    all_404 = True
    for path in paths:
        url = f"{SWIGGY_ORIGIN}{path if '{' not in path else path.format(q=enc_q)}"
        data, status = _swiggy_get_json(url, timeout=2.0)
        if status == 200 and data:
            parsed = _parse_swiggy_places(data)
            if parsed:
                _SWIGGY_ACTIVE_PLACE_PATH = path.replace(enc_q, "{q}")
                return parsed
            all_404 = False
        elif status != 404:
            all_404 = False

    if all_404:
        _SWIGGY_PLACE_COOLDOWN_UNTIL = time.time() + 1800
        _SWIGGY_ACTIVE_PLACE_PATH = ""
        print("Swiggy place-autocomplete returned 404 on all paths — cooldown 30 min")
    return []


def _swiggy_place_resolve_sync(place_id: str, text: str = "") -> Optional[dict]:
    if not place_id:
        return None
    for prefix in ("/dapi/misc/address-recommend", "/mapi/misc/address-recommend"):
        url = f"{SWIGGY_ORIGIN}{prefix}?place_id={urllib.parse.quote(place_id)}"
        data, status = _swiggy_get_json(url, timeout=3.0)
        if status != 200 or not data:
            continue
        items = data.get("data") or []
        if not items:
            continue
        first = items[0]
        loc = (first.get("geometry") or {}).get("location") or {}
        if "lat" not in loc or "lng" not in loc:
            continue
        city = ""
        for comp in first.get("address_components") or []:
            types = comp.get("types") or []
            if "locality" in types or "administrative_area_level_2" in types:
                city = (comp.get("long_name") or "").strip()
                break
        fallback_label = text.split(",")[0].strip() if text else ""
        label = fallback_label or city or "Selected Location"
        return {
            "label": label,
            "sublabel": (first.get("formatted_address") or text).strip(),
            "city": city or label,
            "lat": round(float(loc["lat"]), 5),
            "lng": round(float(loc["lng"]), 5),
        }
    return None


def _arcgis_suggest_sync(q: str, max_sug: int = 6, timeout: float = 2.0) -> list:
    url = (
        "https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/suggest"
        f"?f=json&countryCode=IND&maxSuggestions={max_sug}&text={urllib.parse.quote(q)}"
    )
    data = _http_get_json(url, timeout=timeout)
    if not data:
        return []

    out = []
    for s in data.get("suggestions", []):
        full_text = (s.get("text") or "").strip()
        if not full_text:
            continue
        parts = [p.strip() for p in full_text.split(",") if p.strip() and p.strip().upper() != "IND"]
        main = parts[0] if parts else full_text
        sub = ", ".join(parts[1:]) if len(parts) > 1 else "India"
        city = _extract_city_from_parts(parts, main)
        out.append({
            "label": main,
            "sublabel": sub,
            "city": city,
            "place_id": "",
            "magic_key": s.get("magicKey") or "",
            "full_text": full_text,
            "lat": None,
            "lng": None,
        })
    return out


def _arcgis_resolve_sync(text: str, magic_key: str = "") -> Optional[dict]:
    def query_once(single_line: str, mk: str = "") -> Optional[dict]:
        params = (
            "f=json&countryCode=IND&outFields=City,Nbrhd,Region,Postal,Place_addr,PlaceName"
            f"&maxLocations=1&SingleLine={urllib.parse.quote(single_line)}"
        )
        if mk:
            params += f"&magicKey={urllib.parse.quote(mk)}"
        data = _http_get_json(
            f"https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/findAddressCandidates?{params}",
            timeout=3.5,
        )
        cands = (data or {}).get("candidates") or []
        if not cands:
            return None
        best = cands[0]
        loc = best.get("location") or {}
        if "y" not in loc or "x" not in loc:
            return None
        attrs = best.get("attributes") or {}
        city = (attrs.get("City") or "").strip()
        if not city:
            t_parts = [p.strip() for p in single_line.split(",") if p.strip() and p.strip().upper() != "IND"]
            city = _extract_city_from_parts(t_parts, t_parts[0] if t_parts else single_line)
        nbrhd = (attrs.get("Nbrhd") or "").strip()
        raw_name = (attrs.get("PlaceName") or single_line.split(",")[0]).strip()
        if nbrhd and nbrhd.lower() not in raw_name.lower() and nbrhd.lower() != city.lower():
            label = f"{raw_name}, {nbrhd}"
        else:
            label = raw_name
        return {
            "label": label,
            "sublabel": (attrs.get("Place_addr") or best.get("address") or single_line).strip(),
            "city": city or raw_name,
            "lat": round(float(loc["y"]), 5),
            "lng": round(float(loc["x"]), 5),
        }

    res = query_once(text, magic_key)
    if res:
        return res

    comma_parts = [p.strip() for p in text.split(",") if p.strip()]
    if len(comma_parts) >= 2:
        return query_once(", ".join(comma_parts[1:]))
    return None


def _needs_ai_place_expansion(q: str) -> bool:
    words = [w for w in re.sub(r"[^a-zA-Z0-9\s]", " ", q or "").split() if w]
    if not words:
        return False
    first = words[0].lower()
    if not first.isalpha() or first in NON_ACRONYM_WORDS:
        return False
    if len(words) == 1:
        return 3 <= len(first) <= 7
    return 2 <= len(words) <= 4 and 2 <= len(first) <= 7


def _ai_expand_place_and_search_sync(query: str) -> list:
    q_clean = re.sub(r"\s+", " ", query or "").strip()
    prompt = (
        f'A user typed "{q_clean}" in an Indian food delivery location search box. '
        "If the query contains an acronym or short form (alone or paired with a city/area name) "
        "for real Indian schools, colleges, institutes, railway stations, tech parks, hospitals, or landmarks, "
        "expand the acronym STRICTLY letter-by-letter: EVERY letter of the acronym must match the starting letter "
        "of a main word in the place name in exact order (connector words like 'of', 'and', 'the', 'for', 'in', '&' may be skipped). "
        "If a city/area word is also included in the query, prioritize real places located in or near that city/area. "
        "Return up to 5 real full place names formatted as 'Full Name, City, State'. "
        "If it is not an acronym (already a full locality/city name), return []. "
        "Respond ONLY as a JSON array of strings, nothing else."
    )
    expanded, from_cache = _call_gemini_json_list(
        prompt,
        max_items=5,
        timeout=2.6,
        cache_key=f"place_v2:{q_clean.lower()}",
    )
    if not expanded:
        return []

    if not from_cache:
        print(f"AI place expansion for '{q_clean}': {expanded}")

    def lookup_one(name: str) -> list:
        res = _arcgis_suggest_sync(name, max_sug=2, timeout=1.6)
        if not res and "," in name:
            res = _arcgis_suggest_sync(name.replace(",", " "), max_sug=2, timeout=1.6)
        if res:
            return res
        parts = [p.strip() for p in name.split(",") if p.strip()]
        if len(parts) >= 2:
            main = parts[0]
            sub = ", ".join(parts[1:])
            city = _extract_city_from_parts(parts, main)
            return [{
                "label": main,
                "sublabel": sub,
                "city": city,
                "place_id": "",
                "magic_key": "",
                "full_text": f"{name}, IND",
                "lat": None,
                "lng": None,
            }]
        return []

    merged, seen = [], set()
    with ThreadPoolExecutor(max_workers=5) as pool:
        results = list(pool.map(lookup_one, expanded))

    for batch in results:
        for item in batch:
            key = f"{item['label'].lower()}|{item['sublabel'][:24].lower()}"
            if key not in seen:
                seen.add(key)
                merged.append(item)
    return merged[:6]


def _build_direct_options(brand: str, dish: str) -> list:
    options = []
    b_clean = clean_name(brand)
    d_clean = clean_name(dish)

    if b_clean:
        q_official = urllib.parse.quote_plus(f"{b_clean} official order online india")
        options.append({
            "name": f"{b_clean} Official",
            "note": "Order directly with lower aggregator markup",
            "url": f"https://www.google.com/search?q={q_official}",
        })

    q_ondc = urllib.parse.quote_plus(f"{b_clean} {d_clean}".strip())
    options.append({
        "name": "Magicpin / ONDC Food",
        "note": "Check ONDC network discounts & lower delivery fees",
        "url": f"https://magicpin.in/search?q={q_ondc}",
    })
    options.append({
        "name": "EatClub Direct",
        "note": "Direct cloud kitchen deals & zero packaging fee",
        "url": "https://eatclub.in/",
    })
    return options[:3]


def _dishes_are_comparable(name_a: str, name_b: str) -> bool:
    a = re.sub(r"\[.*?\]|\(.*?\)|[^a-z0-9\s]", " ", (name_a or "").lower()).split()
    b = re.sub(r"\[.*?\]|\(.*?\)|[^a-z0-9\s]", " ", (name_b or "").lower()).split()
    if not a or not b:
        return True
    s_a, s_b = " ".join(a), " ".join(b)
    if s_a in s_b or s_b in s_a:
        return True
    ratio = SequenceMatcher(None, s_a, s_b).ratio()
    overlap = len(set(a) & set(b)) / max(1, min(len(set(a)), len(set(b))))
    return ratio >= 0.58 or overlap >= 0.6


def _calc_gst(subtotal: float, packaging_fee: float, platform_fee: float, discount: float = 0.0) -> float:
    return round(max(0.0, subtotal - discount + packaging_fee) * 0.05 + platform_fee * 0.18, 2)


def _normalize_item_fields(item: dict) -> dict:
    out = dict(item)
    app_name = out.get("app", "Swiggy")
    sub = round(float(out.get("base_price") or 0), 2)
    def_del = SWIGGY_DEFAULT_DELIVERY if app_name == "Swiggy" else ZOMATO_DEFAULT_DELIVERY
    def_plat = SWIGGY_DEFAULT_PLATFORM if app_name == "Swiggy" else ZOMATO_DEFAULT_PLATFORM

    del_fee = round(float(out["delivery_fee"]), 2) if out.get("delivery_fee") is not None else def_del
    del_src = out.get("delivery_fee_source") or "est"
    pack_fee = round(float(out["packaging_fee"]), 2) if out.get("packaging_fee") is not None else DEFAULT_PACKAGING
    plat_fee = round(float(out["platform_fee"]), 2) if out.get("platform_fee") is not None else def_plat
    disc = round(float(out.get("discount") or 0), 2)
    gst = _calc_gst(sub, pack_fee, plat_fee, disc)
    final_price = round(max(0.0, sub + del_fee + pack_fee + plat_fee + gst - disc), 2)

    out["base_price"] = sub
    out["delivery_fee"] = del_fee
    out["delivery_fee_source"] = del_src
    out["packaging_fee"] = pack_fee
    out["platform_fee"] = plat_fee
    out["discount"] = disc
    out["gst"] = gst
    out["final_price"] = final_price
    out["offers"] = out.get("offers") if isinstance(out.get("offers"), list) else []
    return out


def _est_bill(item: dict) -> float:
    return _normalize_item_fields(item)["final_price"]


@app.get("/")
async def serve_index():
    if os.path.isfile("static/index.html"):
        return FileResponse("static/index.html")
    return {"status": "FOOD COMPARE API running"}


@app.get("/api/health")
async def health_check():
    return {"status": "ok"}


@app.get("/api/suggest/dish")
async def suggest_dish(q: str = "", lat: float = 19.0760, lng: float = 72.8777):
    query = (q or "").strip()
    if len(query) < 2:
        return {"suggestions": []}

    def fetch_live_swiggy_dishes():
        url = (
            f"{SWIGGY_ORIGIN}/dapi/restaurants/search/suggest"
            f"?lat={lat}&lng={lng}&str={urllib.parse.quote(query)}&trackingId=null"
        )
        data, _ = _swiggy_get_json(url, timeout=2.5)
        out = []
        if data:
            for s in data.get("data", {}).get("suggestions", []):
                if s.get("type") in ("DISH", "RESTAURANT_DISH"):
                    txt = clean_name(s.get("text") or "")
                    if txt:
                        out.append({"name": txt, "tag": "Live Menu"})
        return out[:5]

    def fetch_ai_dishes():
        if len(query) < 3:
            return []
        prompt = (
            f'A user typed "{query}" in an Indian food delivery search box. '
            "Fix any spelling mistakes or understand their craving, and return 5 exact popular "
            "restaurant dish names in India that match what they want. "
            'Respond ONLY as a JSON array of strings, e.g. ["Dish 1", "Dish 2"].'
        )
        names, _ = _call_gemini_json_list(prompt, max_items=5, timeout=2.6, cache_key=f"dish:{query.lower()}")
        return [{"name": n, "tag": "AI Match ✨"} for n in names]

    live_res, ai_res = await asyncio.gather(
        asyncio.to_thread(fetch_live_swiggy_dishes),
        asyncio.to_thread(fetch_ai_dishes),
    )

    merged, seen = [], set()
    for item in (ai_res + live_res):
        key = item["name"].lower()
        if key not in seen:
            seen.add(key)
            merged.append(item)

    return {"suggestions": merged[:8]}


@app.get("/api/suggest/brand")
async def suggest_brand(q: str = "", lat: float = 19.0760, lng: float = 72.8777):
    query = (q or "").strip()
    if len(query) < 2:
        return {"suggestions": []}

    def fetch_live_swiggy_brands():
        url = (
            f"{SWIGGY_ORIGIN}/dapi/restaurants/search/suggest"
            f"?lat={lat}&lng={lng}&str={urllib.parse.quote(query)}&trackingId=null"
        )
        data, _ = _swiggy_get_json(url, timeout=2.5)
        out = []
        if data:
            for s in data.get("data", {}).get("suggestions", []):
                if s.get("type") == "RESTAURANT":
                    txt = strip_locality_tag(clean_name(s.get("text") or ""))
                    if txt:
                        out.append({"name": txt, "tag": "Live Outlet"})
        return out[:5]

    def fetch_ai_brands():
        if len(query) < 3:
            return []
        prompt = (
            f'A user typed "{query}" in a restaurant/food brand search box in India. '
            "Expand short forms or fix typos and return up to 4 well-known restaurant or cloud-kitchen brand names in India. "
            'Respond ONLY as a JSON array of strings, e.g. ["Brand 1", "Brand 2"].'
        )
        names, _ = _call_gemini_json_list(prompt, max_items=4, timeout=2.6, cache_key=f"brand:{query.lower()}")
        return [{"name": n, "tag": "AI Brand ✨"} for n in names]

    live_res, ai_res = await asyncio.gather(
        asyncio.to_thread(fetch_live_swiggy_brands),
        asyncio.to_thread(fetch_ai_brands),
    )

    merged, seen = [], set()
    for item in (live_res + ai_res):
        key = item["name"].lower()
        if key not in seen:
            seen.add(key)
            merged.append(item)

    return {"suggestions": merged[:7]}


@app.get("/api/suggest/location")
async def suggest_location(q: str = ""):
    query = (q or "").strip()
    if len(query) < 2:
        return {"suggestions": []}

    places_key = _get_places_api_key()
    if places_key and time.time() >= _GP_COOLDOWN_UNTIL:
        gp_res = await asyncio.to_thread(_google_places_new_suggest_sync, query, places_key)
        if gp_res is not None:
            print(f"Location source=google_places_new q='{query}' count={len(gp_res)}")
            if gp_res:
                return {"suggestions": gp_res}

    swiggy_res = await asyncio.to_thread(_swiggy_place_suggest_sync, query)
    if swiggy_res:
        print(f"Location source=swiggy q='{query}' count={len(swiggy_res)}")
        return {"suggestions": swiggy_res}

    if _needs_ai_place_expansion(query):
        ai_res, arc_res = await asyncio.gather(
            asyncio.to_thread(_ai_expand_place_and_search_sync, query),
            asyncio.to_thread(_arcgis_suggest_sync, query),
        )
        merged, seen = [], set()
        for it in (ai_res + arc_res):
            key = f"{it['label'].lower()}|{it['sublabel'][:24].lower()}"
            if key not in seen:
                seen.add(key)
                merged.append(it)
        print(f"Location source=ai+arcgis q='{query}' ai={len(ai_res)} arc={len(arc_res)}")
        return {"suggestions": merged[:6]}

    arc_res = await asyncio.to_thread(_arcgis_suggest_sync, query)
    print(f"Location source=arcgis q='{query}' count={len(arc_res)}")
    return {"suggestions": arc_res}


@app.get("/api/resolve-place")
async def resolve_place(place_id: str = "", text: str = "", magic_key: str = ""):
    places_key = _get_places_api_key()
    if place_id and places_key:
        gp_det = await asyncio.to_thread(_google_places_new_details_sync, place_id, text, places_key)
        if gp_det:
            return gp_det

    if place_id:
        sw_det = await asyncio.to_thread(_swiggy_place_resolve_sync, place_id, text)
        if sw_det:
            return sw_det

    if text:
        arc_det = await asyncio.to_thread(_arcgis_resolve_sync, text, magic_key)
        if arc_det:
            return arc_det

    raise HTTPException(status_code=404, detail="Could not resolve location coordinates.")


@app.get("/api/reverse-geocode")
async def reverse_geocode(lat: float, lng: float):
    def fetch_rev():
        url = (
            "https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/reverseGeocode"
            f"?f=json&location={lng},{lat}"
        )
        data = _http_get_json(url, timeout=3.5)
        addr = (data or {}).get("address") or {}
        nbrhd = (addr.get("Neighborhood") or addr.get("District") or addr.get("Subregion") or "").strip()
        city = (addr.get("City") or addr.get("MetroArea") or addr.get("Region") or "Current Location").strip()
        label = nbrhd if nbrhd and nbrhd.lower() != city.lower() else city
        return {
            "label": label,
            "city": city,
            "lat": round(float(lat), 5),
            "lng": round(float(lng), 5),
        }

    return await asyncio.to_thread(fetch_rev)


@app.post("/api/compare")
async def compare_prices(req: CompareRequest):
    dish = clean_name(req.dish)
    brand = clean_name(req.brand or "")
    area = clean_name(req.area or req.location)
    location = clean_name(req.location or area)

    if not dish or not location:
        raise HTTPException(status_code=400, detail="Dish and delivery area are required.")

    lat, lng = req.lat, req.lng
    places_key = _get_places_api_key()
    if (lat is None or lng is None) and places_key:
        gp_list = await asyncio.to_thread(_google_places_new_suggest_sync, area or location, places_key)
        if gp_list:
            if gp_list[0].get("lat") is not None and gp_list[0].get("lng") is not None:
                lat, lng = gp_list[0]["lat"], gp_list[0]["lng"]
                if not req.location:
                    location = gp_list[0]["city"]
            elif gp_list[0].get("place_id"):
                gp_res = await asyncio.to_thread(
                    _google_places_new_details_sync, gp_list[0]["place_id"], gp_list[0]["full_text"], places_key
                )
                if gp_res:
                    lat, lng = gp_res["lat"], gp_res["lng"]
                    if not req.location:
                        location = gp_res["city"]

    if lat is None or lng is None:
        sw_list = await asyncio.to_thread(_swiggy_place_suggest_sync, area or location)
        if sw_list and sw_list[0].get("place_id"):
            sw_res = await asyncio.to_thread(_swiggy_place_resolve_sync, sw_list[0]["place_id"], sw_list[0]["full_text"])
            if sw_res:
                lat, lng = sw_res["lat"], sw_res["lng"]
                if not req.location:
                    location = sw_res["city"]

    if lat is None or lng is None:
        resolved = await asyncio.to_thread(_arcgis_resolve_sync, area or location, "")
        if resolved:
            lat, lng = resolved["lat"], resolved["lng"]
            if not req.location:
                location = resolved["city"]

    if lat is None or lng is None:
        return {
            "status": "not_serviceable",
            "message": f"Could not pinpoint delivery coordinates for '{area or location}'. Please pick an area from the dropdown.",
            "dish": dish,
            "brand": brand,
            "location": location,
            "area": area,
            "direct_options": _build_direct_options(brand, dish),
        }

    cache_key = f"{dish.lower()}|{brand.lower()}|{round(lat, 3)}|{round(lng, 3)}"
    now = time.time()
    if not req.force_refresh and cache_key in COMPARE_CACHE:
        ts, cached_payload = COMPARE_CACHE[cache_key]
        if now - ts < CACHE_TTL_SECONDS:
            return cached_payload

    raw_items = await fetch_all_prices(
        dish=dish,
        location=location,
        brand=brand,
        lat=lat,
        lng=lng,
        area=area or location,
    )

    if not raw_items:
        return {
            "status": "not_serviceable",
            "message": f"No live Swiggy or Zomato listings found for '{dish}' near {area or location}.",
            "dish": dish,
            "brand": brand,
            "location": location,
            "area": area or location,
            "direct_options": _build_direct_options(brand, dish),
        }

    norm_items = [_normalize_item_fields(it) for it in raw_items if isinstance(it, dict) and (it.get("base_price") or 0) > 0]

    target_brand_options = []
    other_options = []

    if brand:
        brand_swiggy = [i for i in norm_items if i["app"] == "Swiggy" and brands_are_same(i["restaurant"], brand)]
        brand_zomato = [i for i in norm_items if i["app"] == "Zomato" and brands_are_same(i["restaurant"], brand)]

        best_s = brand_swiggy[0] if brand_swiggy else None
        best_z = brand_zomato[0] if brand_zomato else None

        if best_s and best_z:
            best_pair = (best_s, best_z, _dishes_are_comparable(best_s["dish_name"], best_z["dish_name"]))
            for s_cand in brand_swiggy:
                for z_cand in brand_zomato:
                    if _dishes_are_comparable(s_cand["dish_name"], z_cand["dish_name"]):
                        best_pair = (s_cand, z_cand, True)
                        break
                if best_pair[2]:
                    break

            s_chosen = dict(best_pair[0], same_dish_pair=best_pair[2])
            z_chosen = dict(best_pair[1], same_dish_pair=best_pair[2])
            target_brand_options = [s_chosen, z_chosen]
        elif best_s:
            target_brand_options = [dict(best_s, same_dish_pair=True)]
        elif best_z:
            target_brand_options = [dict(best_z, same_dish_pair=True)]

        for it in norm_items:
            if not brands_are_same(it["restaurant"], brand):
                other_options.append(it)
    else:
        other_options = list(norm_items)

    other_options.sort(key=lambda x: (0 if x.get("is_open", True) else 1, x["final_price"]))

    same_brand_groups = []
    if not brand:
        grouped = {}
        for it in other_options:
            b_key = canonical_brand_key(it["restaurant"])
            if not b_key:
                continue
            grouped.setdefault(b_key, {"brand_name": strip_locality_tag(it["restaurant"]), "by_app": {}})
            if it["app"] not in grouped[b_key]["by_app"]:
                grouped[b_key]["by_app"][it["app"]] = it

        for g in grouped.values():
            if len(g["by_app"]) >= 2:
                opts = list(g["by_app"].values())
                opts.sort(key=lambda x: (0 if x.get("is_open", True) else 1, x["final_price"]))
                same_brand_groups.append({
                    "brand_name": g["brand_name"],
                    "options": opts,
                })

    response_payload = {
        "status": "ok",
        "dish": dish,
        "brand": brand,
        "location": location,
        "area": area or location,
        "target_brand_options": target_brand_options,
        "same_brand_groups": same_brand_groups[:6],
        "other_options": other_options,
        "direct_options": _build_direct_options(brand, dish),
    }

    COMPARE_CACHE[cache_key] = (now, response_payload)
    return response_payload
