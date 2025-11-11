import requests
from bs4 import BeautifulSoup
from PIL import Image
import io
import os
import time
import json
import shutil
import subprocess
import argparse
import threading
import sys
import select
from collections import deque
import random
import math
import urllib.parse
from urllib.parse import urljoin, urlparse
from difflib import SequenceMatcher

DEFAULT_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/129.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

def create_session():
    session = requests.Session()
    session.headers.update(DEFAULT_HEADERS)
    return session

def get_page_content(session, url):
    """Fetches the content of a web page."""
    try:
        response = session.get(url, timeout=10)
        # Raise an exception for bad status codes (4xx or 5xx)
        response.raise_for_status()
        return response.text, response.url
    except requests.exceptions.RequestException as e:
        print(f"Error fetching {url}: {e}")
        return None, url

from config import PRIORITY_URL_KEYWORDS, PRIORITY_TEXT_PHRASES, CANVAS_WIDTH, CANVAS_HEIGHT, COLLISION_RELAX_ITERS
import re

def _normalize_text(text: str) -> str:
    return "".join(ch.lower() for ch in text if ch.isalnum() or ch.isspace())

def _page_topic_string(soup: BeautifulSoup, url: str) -> str:
    # Use document title only; do not fallback to URL/path to avoid bias
    if soup.title:
        title_text = soup.title.get_text(" ", strip=True)
        if title_text:
            return _normalize_text(title_text)
    return ""

def _similarity(a: str, b: str) -> float:
    if not a or not b:
        return 0.0
    return SequenceMatcher(None, a, b).ratio()

def find_first_link(soup, base_url, current_url=None, visited_paths=None):
    """Rank links by similarity to current page topic and return the best valid one."""
    # Prefer content area to avoid navigational links
    content_root = soup.find(id="mw-content-text") or soup
    topic = _page_topic_string(soup, current_url or base_url)
    best_url = None
    best_score = -1.0
    for link_tag in content_root.find_all('a'):
        href = link_tag.get('href')
        if not href:
            continue
        # Skip in-page fragments and non-http(s)
        if href.startswith('#') or href.startswith('javascript:'):
            continue
        next_url = urljoin(base_url, href)
        parsed_url = urllib.parse.urlparse(next_url)
        if parsed_url.scheme not in ['http', 'https'] or not parsed_url.netloc:
            continue
        # Skip Tumblr tag listing pages
        if "/tagged/" in parsed_url.path.lower():
            continue
        # Avoid same-page fragment loops
        if current_url:
            cur = urllib.parse.urlparse(current_url)
            if (parsed_url.scheme, parsed_url.netloc, parsed_url.path) == (cur.scheme, cur.netloc, cur.path):
                continue
        # Avoid revisiting previously seen paths
        if visited_paths and (parsed_url.netloc, parsed_url.path) in visited_paths:
            continue
        # For Wikipedia, prefer article namespace and skip meta pages
        if parsed_url.netloc.endswith("wikipedia.org"):
            path = parsed_url.path
            if path.startswith("/wiki/"):
                basename = path.split("/wiki/", 1)[1]
                disallowed_prefixes = (
                    "Special:", "Help:", "File:", "Template:", "Category:",
                    "Portal:", "Talk:", "Wikipedia:", "MediaWiki:"
                )
                if any(basename.startswith(p) for p in disallowed_prefixes):
                    continue
                # Skip disambiguation pages
                if basename.endswith("(disambiguation)"):
                    continue
            else:
                # Skip other non-article endpoints on Wikipedia
                continue
        # Compute rudimentary character-level similarity to stay on topic
        anchor_text = _normalize_text(link_tag.get_text(" ", strip=True) or "")
        path_text = _normalize_text(parsed_url.path)
        score = max(_similarity(anchor_text, topic), _similarity(path_text, topic))
        if score > best_score:
            best_score = score
            best_url = next_url
    return best_url

def _path_to_dir(base_dir: str, path_indices):
    """Create nested directories like images/0/1/0 for the current traversal path."""
    subpath = os.path.join(*[str(i) for i in path_indices]) if path_indices else ""
    return os.path.join(base_dir, subpath) if subpath else base_dir

# ------------------------------
# YouTube crawling and clipping
# ------------------------------

def _extract_balanced_json(html: str, marker: str) -> dict:
    """Find and parse a JSON object that starts after 'marker'."""
    idx = html.find(marker)
    if idx == -1:
        return {}
    start = idx + len(marker)
    # Skip whitespace and equals
    while start < len(html) and html[start] in " \n\r\t=":
        start += 1
    # Find first '{'
    while start < len(html) and html[start] != '{':
        start += 1
    if start >= len(html) or html[start] != '{':
        return {}
    brace = 0
    end = start
    in_string = False
    escape = False
    while end < len(html):
        ch = html[end]
        if in_string:
            if escape:
                escape = False
            elif ch == '\\\\':
                escape = True
            elif ch == '\"':
                in_string = False
        else:
            if ch == '\"':
                in_string = True
            elif ch == '{':
                brace += 1
            elif ch == '}':
                brace -= 1
                if brace == 0:
                    end += 1
                    break
        end += 1
    try:
        return json.loads(html[start:end])
    except Exception:
        return {}

def _iter_dicts_with_key(obj, key_name):
    """Yield dicts that contain key_name anywhere within nested structures."""
    if isinstance(obj, dict):
        if key_name in obj:
            yield obj
        for v in obj.values():
            yield from _iter_dicts_with_key(v, key_name)
    elif isinstance(obj, list):
        for item in obj:
            yield from _iter_dicts_with_key(item, key_name)

def _get_recommended_videos_from_html(html: str):
    """Parse YouTube watch page HTML to extract recommended (url, title) pairs."""
    data = _extract_balanced_json(html, "ytInitialData")
    if not data:
        data = _extract_balanced_json(html, "var ytInitialData =")
    results = []
    for d in _iter_dicts_with_key(data, "compactVideoRenderer"):
        cvr = d.get("compactVideoRenderer") or {}
        vid = cvr.get("videoId")
        title_obj = cvr.get("title") or {}
        title = ""
        if isinstance(title_obj.get("simpleText"), str):
            title = title_obj["simpleText"]
        else:
            runs = title_obj.get("runs") or []
            if runs and isinstance(runs[0], dict):
                title = runs[0].get("text") or ""
        if vid:
            results.append((
                f"https://www.youtube.com/watch?v={vid}",
                title
            ))
    return results

def _get_recommended_videos_via_ytdlp(url: str):
    """Fallback: use yt-dlp metadata (no download) to get related videos."""
    try:
        import yt_dlp
    except ImportError:
        return []
    ydl_opts = {
        "quiet": True,
        "noplaylist": True,
        "skip_download": True,
        # Use alternative clients to improve extraction reliability
        "extractor_args": {"youtube": {"player_client": ["android", "web"]}},
        # Use Chrome cookies (Default profile) to bypass consent/age/SABR gating
        "cookiesfrombrowser": ("chrome", "Default", None, None),
    }
    try:
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(url, download=False)
            recos = []
            # yt-dlp exposes related videos under 'related_videos' (if present)
            for rv in (info.get("related_videos") or []):
                vid = rv.get("id") or rv.get("url")
                title = rv.get("title") or ""
                if not vid:
                    continue
                watch_url = f"https://www.youtube.com/watch?v={vid}" if len(vid) == 11 else vid
                recos.append((watch_url, title))
            return recos
    except Exception:
        # Retry without cookies if browser DB is locked/unavailable
        try:
            ydl_opts.pop("cookiesfrombrowser", None)
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                info = ydl.extract_info(url, download=False)
                recos = []
                for rv in (info.get("related_videos") or []):
                    vid = rv.get("id") or rv.get("url")
                    title = rv.get("title") or ""
                    if not vid:
                        continue
                    watch_url = f"https://www.youtube.com/watch?v={vid}" if len(vid) == 11 else vid
                    recos.append((watch_url, title))
                return recos
        except Exception:
            return []

def _get_video_metadata_via_ytdlp(url: str):
    """Fetch title and description via yt-dlp without downloading."""
    try:
        import yt_dlp
    except ImportError:
        return {}
    ydl_opts = {
        "quiet": True,
        "noplaylist": True,
        "skip_download": True,
    }
    try:
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(url, download=False)
            return {
                "title": info.get("title") or "",
                "description": info.get("description") or "",
                "channel": info.get("channel") or "",
            }
    except Exception:
        # Retry without cookies
        try:
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                info = ydl.extract_info(url, download=False)
                return {
                    "title": info.get("title") or "",
                    "description": info.get("description") or "",
                    "channel": info.get("channel") or "",
                }
        except Exception:
            return {}

def _search_videos_via_ytdlp(query: str, limit: int = 5):
    """Final fallback: use yt-dlp's ytsearch to find similar videos by title."""
    try:
        import yt_dlp
    except ImportError:
        return []
    if not query:
        return []
    ydl_opts = {
        "quiet": True,
        "noplaylist": True,
        "skip_download": True,
        "extract_flat": True,
    }
    search_url = f"ytsearch{limit}:{query}"
    try:
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(search_url, download=False)
            entries = info.get("entries") or []
            results = []
            for e in entries:
                url = e.get("url")
                title = e.get("title") or ""
                if not url:
                    continue
                # e["url"] may be the id when extract_flat=True
                watch_url = f"https://www.youtube.com/watch?v={url}" if len(url) == 11 else url
                results.append((watch_url, title))
            return results
    except Exception:
        return []

def _get_video_title_via_html(html: str) -> str:
    """Extract current video title from HTML title/meta tags."""
    soup = BeautifulSoup(html, 'html.parser')
    if soup.title and soup.title.string:
        return soup.title.string.strip()
    og = soup.find("meta", attrs={"property": "og:title"})
    if og and og.get("content"):
        return og["content"].strip()
    return ""

def _extract_video_id(url: str) -> str:
    """Best-effort extraction of a YouTube video ID from URL."""
    try:
        parsed = urlparse(url)
        if "youtu.be" in parsed.netloc:
            # youtu.be/<id>
            vid = (parsed.path or "").lstrip("/").split("/")[0]
            return vid if len(vid) == 11 else ""
        if "youtube.com" in parsed.netloc:
            qs = urllib.parse.parse_qs(parsed.query)
            vid = (qs.get("v") or [""])[0]
            return vid if len(vid) == 11 else ""
        # Fallback: if the whole string looks like an ID
        return url if len(url) == 11 else ""
    except Exception:
        return ""

def _dedupe_and_filter_recos(recos, current_id: str, visited_ids: set, queued_ids: set):
    """Remove duplicates and already seen/queued/current videos from recos."""
    seen_local = set()
    filtered = []
    for url, title in recos:
        vid = _extract_video_id(url)
        if not vid:
            continue
        if vid == current_id:
            continue
        if vid in visited_ids or vid in queued_ids:
            continue
        if vid in seen_local:
            continue
        seen_local.add(vid)
        filtered.append((url, title))
    return filtered

## removed unused ranking helper

def _is_priority_reco(url: str, title: str) -> bool:
    url_lc = (url or "").lower()
    title_lc = (title or "").lower()
    return any(k in url_lc for k in PRIORITY_URL_KEYWORDS) or any(p in title_lc for p in PRIORITY_TEXT_PHRASES)

## removed unused oscillation helper

## removed unused order builder

## removed unused picker

## removed unused middle-with-priority

def _select_least_with_priority(recos, current_title: str):
    """From this specific video's related list: choose the two least similar items,
    keeping nuclear/climate priority preferred when present."""
    if not recos:
        return []
    topic = _normalize_text(current_title or "")
    # Score similarity
    scored = []
    for (u, t) in recos:
        title_norm = _normalize_text(t or "")
        sim = _similarity(title_norm, topic)
        is_prio = _is_priority_reco(u, t)
        scored.append((sim, is_prio, u, t))
    # Prefer priority: among priority pick least similar; else among all pick least similar
    prios = [s for s in scored if s[1]]
    def pick_least(pool):
        if not pool:
            return []
        pool_sorted = sorted(pool, key=lambda x: x[0])  # ascending similarity
        out = []
        for item in pool_sorted:
            if len(out) >= 2:
                break
            out.append((item[2], item[3]))
        return out
    chosen = pick_least(prios)
    if len(chosen) < 2:
        # Fill remaining from non-priority, least similar
        non_prios = [s for s in scored if not s[1] and (s[2], s[3]) not in chosen]
        chosen += pick_least(non_prios)[: max(0, 2 - len(chosen))]
    return chosen[:2]

def _normalize_tokens(text: str) -> set[str]:
    if not text:
        return set()
    toks = re.findall(r"[A-Za-z0-9]+", text.lower())
    return {t for t in toks if len(t) > 2}

def _select_diverse_with_priority(
    recos,
    current_title: str,
    current_desc: str,
    current_channel: str | None,
    recent_channels: list[str],
    video_metadata: dict,
    seed_tokens: set[str],
):
    """Choose two with maximum diversity score:
    - least similar to current title+desc
    - penalize channels seen recently or same as current
    - penalize seed token overlap
    - small boost for priority words
    """
    if not recos:
        return []
    topic = (current_title or "") + " " + (current_desc or "")
    topic_n = _normalize_text(topic)
    scored = []
    recent_set = set(ch.lower() for ch in recent_channels if ch)
    seed = seed_tokens or set()
    for (u, t) in recos:
        meta = video_metadata.get(_extract_video_id(u), {})
        cand_desc = meta.get("description") or ""
        cand_channel = (meta.get("channel") or "").lower()
        cand_text = (t or "") + " " + cand_desc
        sim = _similarity(_normalize_text(cand_text), topic_n)  # 0..1
        channel_penalty = 1.0 if (cand_channel and (cand_channel in recent_set or (current_channel and cand_channel == current_channel.lower()))) else 0.0
        toks = _normalize_tokens(cand_text)
        overlap = len(toks & seed) / max(1, len(toks))
        priority = 1.0 if _is_priority_reco(u, t) else 0.0
        # Higher is better (more diverse)
        score = (1.0 - sim) + 0.6 * channel_penalty + 0.4 * overlap + 0.2 * priority
        scored.append((score, u, t))
    scored.sort(key=lambda x: x[0], reverse=True)
    out = [(u, t) for _, u, t in scored[:2]]
    return out

def _has_ffmpeg() -> bool:
    return shutil.which("ffmpeg") is not None

def _download_middle_clip_with_ytdlp(url: str, out_dir: str, clip_basename: str) -> bool:
    """Download video and cut middle 10 seconds using ffmpeg. Returns True on success."""
    try:
        import yt_dlp
    except ImportError:
        print("yt-dlp is not installed. Activate your venv and run: pip install yt-dlp")
        return False
    os.makedirs(out_dir, exist_ok=True)
    MAX_FULL_DOWNLOAD_BYTES = 100 * 1024 * 1024  # 100 MB
    ydl_opts = {
        "quiet": True,
        "noplaylist": True,
        "merge_output_format": "mp4",
        "outtmpl": os.path.join(out_dir, "%(id)s.%(ext)s"),
        "format": "bv*+ba/b",
        "cookiesfrombrowser": ("chrome", "Default", None, None),
    }
    try:
        # First probe metadata to decide if we should partial-download
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(url, download=False)
            duration = info.get("duration")
            filesize = info.get("filesize") or info.get("filesize_approx")
            # Decide mid segment
            mid_start = float(duration) / 2.0 - 5.0 if duration else 0.0
            mid_start = max(0.0, mid_start)
            if filesize and filesize > MAX_FULL_DOWNLOAD_BYTES:
                # Ask yt-dlp to download only the middle 10s to save bandwidth
                start_s = max(0.0, mid_start)
                end_s = start_s + 10.0
                # Use download-sections with second precision
                ydl_opts["download_sections"] = [f"*{int(start_s)}-{int(end_s)}"]
        # Now perform the actual download (full or partial depending on ydl_opts)
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(url, download=True)
            duration = info.get("duration")
            vid = info.get("id")
            ext = info.get("ext") or "mp4"
            if not duration or not vid:
                print("Could not determine duration or video id.")
                return False
            input_path = os.path.join(out_dir, f"{vid}.{ext}")
            if not os.path.exists(input_path):
                # Try common merged extension fallback
                alt_path = os.path.join(out_dir, f"{vid}.mp4")
                input_path = alt_path if os.path.exists(alt_path) else input_path
            # Compute middle 10 seconds
            start = max(0.0, (duration / 2.0) - 5.0)
            output_path = os.path.join(out_dir, f"{clip_basename}.mp4")
            if not _has_ffmpeg():
                print("ffmpeg not found; saving full video instead of a 10s clip.")
                try:
                    os.replace(input_path, output_path)
                    return True
                except Exception:
                    return False
            # Use ffmpeg to cut middle 10s
            cmd = [
                "ffmpeg", "-y",
                "-ss", f"{start}",
                "-i", input_path,
                "-t", "10",
                "-c:v", "libx264",
                "-c:a", "aac",
                output_path
            ]
            proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if proc.returncode != 0:
                print(f"ffmpeg failed: {proc.stderr.decode(errors='ignore')[:300]}")
                return False
            # Optionally remove the full file to save space
            try:
                os.remove(input_path)
            except Exception:
                pass
            return True
    except Exception as e:
        # Retry without cookies if the cookie DB cannot be accessed
        try:
            ydl_opts.pop("cookiesfrombrowser", None)
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                info = ydl.extract_info(url, download=True)
                duration = info.get("duration")
                vid = info.get("id")
                ext = info.get("ext") or "mp4"
                if not duration or not vid:
                    print("Could not determine duration or video id.")
                    return False
                input_path = os.path.join(out_dir, f"{vid}.{ext}")
                if not os.path.exists(input_path):
                    alt_path = os.path.join(out_dir, f"{vid}.mp4")
                    input_path = alt_path if os.path.exists(alt_path) else input_path
                start = max(0.0, (duration / 2.0) - 5.0)
                output_path = os.path.join(out_dir, f"{clip_basename}.mp4")
                if not _has_ffmpeg():
                    print("ffmpeg not found; saving full video instead of a 10s clip.")
                    try:
                        os.replace(input_path, output_path)
                        return True
                    except Exception:
                        return False
                cmd = [
                    "ffmpeg", "-y",
                    "-ss", f"{start}",
                    "-i", input_path,
                    "-t", "10",
                    "-c:v", "libx264",
                    "-c:a", "aac",
                    output_path
                ]
                proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                if proc.returncode != 0:
                    print(f"ffmpeg failed: {proc.stderr.decode(errors='ignore')[:300]}")
                    return False
                try:
                    os.remove(input_path)
                except Exception:
                    pass
                return True
        except Exception as e2:
            print(f"Failed to download/clip video: {e2}")
            return False

def start_crawl_youtube(start_url, max_pages=100, max_seconds=60, max_bytes=None):
    """Time/time-and-size-bound BFS crawl for YouTube. For each video, download middle 10s clip into
    nested folders; expand top-2 recommended videos (ranked by similarity and priority).
    Priority (nuclear/climate) videos are preferred but do not stop traversal. If max_bytes is set,
    stop once the 'videos' folder reaches or exceeds that size."""
    save_dir = "videos"
    os.makedirs(save_dir, exist_ok=True)
    session = create_session()
    pages_visited = 0
    # Diversity memory
    recent_channels = deque(maxlen=8)
    seed_tokens: set[str] = set()
    start_time = time.monotonic()
    # Setup 'press q + Enter to stop' listener
    print("Press 'q' then Enter at any time to stop gracefully.")
    stop_flag = {"stop": False}
    def _quit_listener():
        while True:
            try:
                r, _, _ = select.select([sys.stdin], [], [], 0.25)
                if r:
                    line = sys.stdin.readline().strip().lower()
                    if line == 'q' or line.startswith('q '):
                        stop_flag["stop"] = True
                        print("Stop requested. Finishing current step and exiting...")
                        return
                if stop_flag["stop"]:
                    return
            except Exception:
                return
    listener_thread = threading.Thread(target=_quit_listener, daemon=True)
    listener_thread.start()
    # Folder size helper
    def _dir_size_bytes(path: str) -> int:
        total = 0
        for root, _, files in os.walk(path):
            for name in files:
                try:
                    total += os.path.getsize(os.path.join(root, name))
                except Exception:
                    pass
        return total
    # Persistence: state and web files
    state_path = os.path.join(save_dir, "video_state.json")
    tree_path = os.path.join(save_dir, "video_tree.json")  # legacy (kept for compatibility)
    web_path = os.path.join(save_dir, "video_web.json")
    def _save_state():
        try:
            state = {
                "start_url": start_url,
                "queue": list(queue),
                "visited_ids": list(visited_ids),
                "queued_ids": list(queued_ids),
                "saved_ids": list(saved_ids),
                "video_state": video_state,
                "pages_visited": pages_visited,
            }
            with open(state_path, "w", encoding="utf-8") as f:
                json.dump(state, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"Failed to save state: {e}")
    def _load_state():
        try:
            if os.path.exists(state_path):
                with open(state_path, "r", encoding="utf-8") as f:
                    return json.load(f)
        except Exception:
            pass
        return None
    # Graph (web) tracking
    if os.path.exists(web_path):
        try:
            with open(web_path, "r", encoding="utf-8") as f:
                web = json.load(f)
        except Exception:
            web = {"nodes": {}, "edges": [], "order": []}
    else:
        web = {"nodes": {}, "edges": [], "order": []}
    edge_set = set()
    for e in web.get("edges", []):
        src = e.get("source")
        tgt = e.get("target")
        if src and tgt:
            edge_set.add((src, tgt))
    def _write_web():
        try:
            with open(web_path, "w", encoding="utf-8") as f:
                json.dump(web, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"Failed to write video web: {e}")
    # Tree structure tracking (deprecated but preserved for compatibility)
    def _ensure_tree_node(root_node, path_indices):
        node = root_node
        for idx in path_indices:
            children = node.setdefault("children", [])
            # Grow children list up to idx
            while len(children) <= idx:
                children.append({"url": "", "title": "", "clip": None, "priority": False, "children": []})
            node = children[idx]
        return node
    def _write_tree(tree_root):
        json_path = tree_path
        try:
            with open(json_path, "w", encoding="utf-8") as f:
                json.dump(tree_root, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"Failed to write video tree: {e}")
    # Metadata file (titles/descriptions)
    metadata_path = os.path.join(save_dir, "video_metadata.json")
    if os.path.exists(metadata_path):
        try:
            with open(metadata_path, "r", encoding="utf-8") as f:
                video_metadata = json.load(f)
        except Exception:
            video_metadata = {}
    else:
        video_metadata = {}
    def _write_metadata():
        try:
            with open(metadata_path, "w", encoding="utf-8") as f:
                json.dump(video_metadata, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"Failed to write video metadata: {e}")

    # Thumbnail and graph rendering helpers
    thumbs_dir = os.path.join(save_dir, "thumbnails")
    os.makedirs(thumbs_dir, exist_ok=True)
    snapshots_dir = os.path.join(save_dir, "growing_graphs")
    os.makedirs(snapshots_dir, exist_ok=True)
    def _ensure_thumbnail_for_id(vid: str) -> str:
        if not vid:
            return ""
        target = os.path.join(thumbs_dir, f"{vid}.jpg")
        if os.path.exists(target) and os.path.getsize(target) > 0:
            return target
        # Try to download YouTube thumbnail
        try:
            # Prefer highest resolution; fall back progressively
            candidates = [
                f"https://img.youtube.com/vi/{vid}/maxresdefault.jpg",
                f"https://img.youtube.com/vi/{vid}/sddefault.jpg",
                f"https://img.youtube.com/vi/{vid}/hqdefault.jpg",
                f"https://img.youtube.com/vi/{vid}/mqdefault.jpg",
            ]
            for url in candidates:
                r = session.get(url, timeout=10)
                if r.status_code == 200 and r.content:
                    with open(target, "wb") as f:
                        f.write(r.content)
                    return target
            return ""
        except Exception:
            return ""
    def _update_web_node(vid: str, url: str, title: str, clip_rel_path: str | None):
        if not vid:
            return
        node = web["nodes"].get(vid) or {}
        node["url"] = url
        node["title"] = title
        if clip_rel_path:
            node["clip"] = clip_rel_path
        # Ensure thumbnail
        thumb_path = _ensure_thumbnail_for_id(vid)
        if thumb_path:
            node["thumb"] = os.path.relpath(thumb_path, save_dir)
        web["nodes"][vid] = node
        if vid not in web.get("order", []):
            web["order"].append(vid)
    def _add_web_edge(src_vid: str, tgt_vid: str):
        if not src_vid or not tgt_vid:
            return
        if (src_vid, tgt_vid) in edge_set:
            return
        edge_set.add((src_vid, tgt_vid))
        web["edges"].append({"source": src_vid, "target": tgt_vid})
    def _draw_arrow(draw, start, end, color=(0,0,0), width=3, arrow_size=10):
        # Draw a plain line (no arrowhead)
        x1, y1 = start
        x2, y2 = end
        draw.line([x1, y1, x2, y2], fill=color, width=width)
    def _render_web_image():
        try:
            from PIL import Image, ImageDraw
        except Exception:
            return
        nodes = web.get("nodes", {})
        edges = web.get("edges", [])
        order = web.get("order", list(nodes.keys()))
        n = len(order)
        if n == 0:
            return
        # Canvas size based on config
        W = CANVAS_WIDTH
        H = CANVAS_HEIGHT
        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        draw = ImageDraw.Draw(img)
        # Force-directed layout with center gravity and radial targets (grow outwards)
        margin = 100
        # Initialize on a sunflower/spiral with radius growing by order index
        cx, cy = W // 2, H // 2
        max_r = int(min(W, H) * 0.42)
        min_r = 20
        index_map = {vid: i for i, vid in enumerate(order)}
        golden_angle = math.pi * (3 - math.sqrt(5))
        positions = {}
        for i, vid in enumerate(order):
            frac = i / max(1, n - 1)
            r = int(min_r + frac * (max_r - min_r))
            theta = i * golden_angle
            x = cx + int(r * math.cos(theta))
            y = cy + int(r * math.sin(theta))
            positions[vid] = (max(margin, min(W - margin, x)),
                              max(margin, min(H - margin, y)))
        # Precompute edge list
        edge_list = [(e.get("source"), e.get("target")) for e in edges if e.get("source") in positions and e.get("target") in positions]
        # Force constants
        area = float(W * H)
        k = math.sqrt(area / max(1, n))
        iterations = min(200, 30 + 5 * n)  # scale iterations lightly with n
        temperature = float(min(W, H)) / 10.0
        def _cool(t): return t * 0.95
        def _repulsive_force(dist): return 0.3 * ((k * k) / max(1e-6, dist))
        def _attractive_force(dist): return (dist * dist) / k
        gravity_coeff = 0.02
        radial_coeff = 0.05
        for _ in range(iterations):
            disp = {vid: [0.0, 0.0] for vid in order}
            # Repulsive forces
            for i in range(n):
                v = order[i]
                vx, vy = positions[v]
                for j in range(i + 1, n):
                    u = order[j]
                    ux, uy = positions[u]
                    dx = vx - ux
                    dy = vy - uy
                    dist = math.hypot(dx, dy) or 1e-6
                    force = _repulsive_force(dist)
                    fx = (dx / dist) * force
                    fy = (dy / dist) * force
                    disp[v][0] += fx
                    disp[v][1] += fy
                    disp[u][0] -= fx
                    disp[u][1] -= fy
            # Attractive forces
            for (sv, tv) in edge_list:
                vx, vy = positions[sv]
                ux, uy = positions[tv]
                dx = vx - ux
                dy = vy - uy
                dist = math.hypot(dx, dy) or 1e-6
                force = _attractive_force(dist)
                fx = (dx / dist) * force
                fy = (dy / dist) * force
                disp[sv][0] -= fx
                disp[sv][1] -= fy
                disp[tv][0] += fx
                disp[tv][1] += fy
            # Center gravity and radial target (grow outwards by insertion order)
            for vid in order:
                x, y = positions[vid]
                # gravity toward center
                gx = (cx - x) * gravity_coeff
                gy = (cy - y) * gravity_coeff
                disp[vid][0] += gx
                disp[vid][1] += gy
                # radial target based on index
                idx = index_map.get(vid, 0)
                frac = idx / max(1, n - 1)
                desired_r = min_r + frac * (max_r - min_r)
                vx = x - cx
                vy = y - cy
                r = math.hypot(vx, vy) or 1e-6
                delta_r = desired_r - r
                # push/pull along radial direction
                disp[vid][0] += (vx / r) * delta_r * radial_coeff
                disp[vid][1] += (vy / r) * delta_r * radial_coeff
            # Apply displacements with cooling and bounds
            for vid in order:
                dx, dy = disp[vid]
                disp_len = math.hypot(dx, dy) or 1e-6
                # Limit maximum displacement to the current temperature
                nx = positions[vid][0] + (dx / disp_len) * min(temperature, disp_len)
                ny = positions[vid][1] + (dy / disp_len) * min(temperature, disp_len)
                # Keep within margins
                nx = max(margin, min(W - margin, nx))
                ny = max(margin, min(H - margin, ny))
                positions[vid] = (nx, ny)
            temperature = _cool(temperature)
        # Quantize to ints
        positions = {vid: (int(x), int(y)) for vid, (x, y) in positions.items()}
        # If only one node, pin it at center and render large; skip scaling
        if n == 1:
            only_vid = order[0]
            positions[only_vid] = (cx, cy)
        # Normalize overall scale so the graph covers at least 50% of the canvas and never exceeds 100%
        if positions and n > 1:
            xs = [p[0] for p in positions.values()]
            ys = [p[1] for p in positions.values()]
            minx, maxx = min(xs), max(xs)
            miny, maxy = min(ys), max(ys)
            span_x = max(1, maxx - minx)
            span_y = max(1, maxy - miny)
            cov_x = span_x / float(W)
            cov_y = span_y / float(H)
            cov = max(cov_x, cov_y)
            scale = 1.0
            if cov < 0.5:
                scale = 0.5 / cov
            elif cov > 1.0:
                scale = 1.0 / cov
            if abs(scale - 1.0) > 1e-6:
                # Scale around center and clamp to margins
                for vid in positions:
                    x, y = positions[vid]
                    sx = cx + (x - cx) * scale
                    sy = cy + (y - cy) * scale
                    sx = max(margin, min(W - margin, int(sx)))
                    sy = max(margin, min(H - margin, int(sy)))
                    positions[vid] = (sx, sy)
            # Recenter after scaling
            xs = [p[0] for p in positions.values()]
            ys = [p[1] for p in positions.values()]
            minx, maxx = min(xs), max(xs)
            miny, maxy = min(ys), max(ys)
            bx = (minx + maxx) // 2
            by = (miny + maxy) // 2
            dx = cx - bx
            dy = cy - by
            for vid in positions:
                x, y = positions[vid]
                positions[vid] = (max(margin, min(W - margin, x + dx)),
                                  max(margin, min(H - margin, y + dy)))
        # Determine thumbnail size and tighten spacing (prefer big images and close nodes)
        if n == 1:
            target_side = 900
        else:
            # Measure nearest neighbor distance
            dmin = None
            for i in range(n):
                xi, yi = positions[order[i]]
                for j in range(i + 1, n):
                    xj, yj = positions[order[j]]
                    d = math.hypot(xi - xj, yi - yj)
                    if dmin is None or d < dmin:
                        dmin = d
            if dmin is None:
                dmin = min(W, H) * 0.5
            # Start with large thumbnails; scale in positions if spacing too big
            target_side = 560 if n <= 12 else 480
            desired_gap_center = target_side * 1.2
            if dmin > desired_gap_center:
                s = desired_gap_center / dmin
                for vid in positions:
                    x, y = positions[vid]
                    sx = cx + (x - cx) * s
                    sy = cy + (y - cy) * s
                    positions[vid] = (max(0, min(W, int(sx))), max(0, min(H, int(sy))))
            # Recenter after tightening
            xs = [p[0] for p in positions.values()]
            ys = [p[1] for p in positions.values()]
            dx = cx - ((min(xs) + max(xs)) // 2)
            dy = cy - ((min(ys) + max(ys)) // 2)
            for vid in positions:
                x, y = positions[vid]
                positions[vid] = (max(0, min(W, x + dx)), max(0, min(H, y + dy)))
        # Overwrite positions with a centered spiral (sunflower) layout and shrink thumbnails if needed
        golden = math.pi * (3 - math.sqrt(5))  # ~2.399
        def _spiral_positions(side):
            # Bring thumbnails roughly twice as close by halving the radial step
            base_r = side * 0.3
            step_r = side * 0.8
            pos = {}
            for i, vid in enumerate(order):
                if i == 0:
                    pos[vid] = (cx, cy)
                    continue
                r = base_r + step_r * math.sqrt(i)
                theta = i * golden
                x = cx + int(r * math.cos(theta))
                y = cy + int(r * math.sin(theta))
                pos[vid] = (x, y)
            return pos
        # Start large and reduce until everything fits
        max_side = 560
        min_side = 120
        side = max_side
        while True:
            positions = _spiral_positions(side)
            half = side // 2
            xs = [p[0] for p in positions.values()]
            ys = [p[1] for p in positions.values()]
            if not xs:
                break
            minx, maxx = min(xs) - half, max(xs) + half
            miny, maxy = min(ys) - half, max(ys) + half
            fits = (minx >= 0 and maxx <= W and miny >= 0 and maxy <= H)
            if fits or side <= min_side:
                break
            side = int(side * 0.9)
        target_side = side
        # Draw edges with endpoints trimmed to thumbnail bounds (approximate by radius)
        edge_trim = max(2, int(target_side * 0.5))
        for e in edges:
            sv = e.get("source")
            tv = e.get("target")
            if sv not in positions or tv not in positions:
                continue
            sx, sy = positions[sv]
            tx, ty = positions[tv]
            dx = tx - sx
            dy = ty - sy
            dist = math.hypot(dx, dy) or 1e-6
            ux = dx / dist
            uy = dy / dist
            start = (sx + ux * edge_trim, sy + uy * edge_trim)
            end = (tx - ux * edge_trim, ty - uy * edge_trim)
            _draw_arrow(draw, start, end, color=(0,0,0), width=4, arrow_size=10)
        # Pre-compute scaled thumbnail sizes for accurate edge trimming
        node_sizes: dict[str, tuple[int, int]] = {}
        for vid in order:
            node = nodes.get(vid, {})
            thumb_rel = node.get("thumb")
            if not thumb_rel:
                continue
            thumb_abs = os.path.join(save_dir, thumb_rel)
            try:
                timg0 = Image.open(thumb_abs)
                # width = target_side, preserve aspect
                w = target_side
                h = int(target_side * (timg0.height / max(1, timg0.width)))
                node_sizes[vid] = (w, h)
                timg0.close()
            except Exception:
                node_sizes[vid] = (target_side, int(target_side * 9 / 16))
        # Clamp all positions so thumbnails never overflow canvas bounds
        for vid, (px, py) in list(positions.items()):
            w, h = node_sizes.get(vid, (target_side, int(target_side * 9 / 16)))
            half_w = w // 2
            half_h = h // 2
            clamped_x = min(W - half_w, max(half_w, px))
            clamped_y = min(H - half_h, max(half_h, py))
            positions[vid] = (clamped_x, clamped_y)
        # Collision-aware compaction (rectangle-rectangle) using a simple spatial hash
        def _hash(x, y, cell):
            return (int(x) // cell, int(y) // cell)
        if n > 1:
            cell = max(64, int(target_side))
            for _ in range(COLLISION_RELAX_ITERS):  # configurable relax iterations
                grid = {}
                # populate grid
                for vid, (x, y) in positions.items():
                    w, h = node_sizes.get(vid, (target_side, int(target_side * 9 / 16)))
                    half_w = w // 2
                    half_h = h // 2
                    min_cx = (x - half_w) // cell
                    max_cx = (x + half_w) // cell
                    min_cy = (y - half_h) // cell
                    max_cy = (y + half_h) // cell
                    for gx in range(int(min_cx), int(max_cx) + 1):
                        for gy in range(int(min_cy), int(max_cy) + 1):
                            grid.setdefault((gx, gy), []).append(vid)
                # resolve overlaps
                moved = False
                for vid, (x, y) in positions.items():
                    w, h = node_sizes.get(vid, (target_side, int(target_side * 9 / 16)))
                    half_w = w // 2
                    half_h = h // 2
                    cx, cy = _hash(x, y, cell)
                    neighbors = []
                    for gx in range(cx - 1, cx + 2):
                        for gy in range(cy - 1, cy + 2):
                            neighbors.extend(grid.get((gx, gy), []))
                    for uid in neighbors:
                        if uid == vid:
                            continue
                        ux, uy = positions[uid]
                        uw, uh = node_sizes.get(uid, (target_side, int(target_side * 9 / 16)))
                        uhalf_w = uw // 2
                        uhalf_h = uh // 2
                        # Check overlap on axes
                        dx = (x - ux)
                        dy = (y - uy)
                        overlap_x = half_w + uhalf_w - abs(dx)
                        overlap_y = half_h + uhalf_h - abs(dy)
                        if overlap_x > 0 and overlap_y > 0:
                            # push apart along the smaller overlap axis
                            if overlap_x < overlap_y:
                                shift = overlap_x / 2 + 1
                                sx = 1 if dx >= 0 else -1
                                x += sx * shift
                                ux -= sx * shift
                            else:
                                shift = overlap_y / 2 + 1
                                sy = 1 if dy >= 0 else -1
                                y += sy * shift
                                uy -= sy * shift
                            positions[vid] = (x, y)
                            positions[uid] = (ux, uy)
                            moved = True
                    # clamp after movement
                    x, y = positions[vid]
                    x = min(W - half_w, max(half_w, int(x)))
                    y = min(H - half_h, max(half_h, int(y)))
                    positions[vid] = (x, y)
                if not moved:
                    break
        # Draw edges with endpoints trimmed to thumbnail bounds
        edge_trim_epsilon = 1e-6
        for e in edges:
            sv = e.get("source")
            tv = e.get("target")
            if sv not in positions or tv not in positions:
                continue
            sx, sy = positions[sv]
            tx, ty = positions[tv]
            dx = tx - sx
            dy = ty - sy
            dist = math.hypot(dx, dy) or 1e-6
            ux = dx / dist
            uy = dy / dist
            sw, sh = node_sizes.get(sv, (target_side, int(target_side * 9 / 16)))
            tw, th = node_sizes.get(tv, (target_side, int(target_side * 9 / 16)))
            # Half sizes
            shw, shh = sw / 2.0, sh / 2.0
            thw, thh = tw / 2.0, th / 2.0
            # Distance from center to rectangle edge along direction (source)
            txs = shw / abs(ux) if abs(ux) > edge_trim_epsilon else float("inf")
            tys = shh / abs(uy) if abs(uy) > edge_trim_epsilon else float("inf")
            trim_s = min(txs, tys)
            # Distance from center to rectangle edge along reverse direction (target)
            txt = thw / abs(ux) if abs(ux) > edge_trim_epsilon else float("inf")
            tyt = thh / abs(uy) if abs(uy) > edge_trim_epsilon else float("inf")
            trim_t = min(txt, tyt)
            start = (sx + ux * trim_s, sy + uy * trim_s)
            end = (tx - ux * trim_t, ty - uy * trim_t)
            _draw_arrow(draw, start, end, color=(0,0,0), width=4, arrow_size=10)
        # Draw nodes (thumbnails)
        for vid in order:
            x, y = positions[vid]
            node = nodes.get(vid, {})
            thumb_rel = node.get("thumb")
            # No backplate/box; only draw thumbnails so only lines/arrows are visible around them
            if thumb_rel:
                thumb_abs = os.path.join(save_dir, thumb_rel)
                try:
                    timg = Image.open(thumb_abs).convert("RGB")
                    # Allow upscaling for visibility with pre-computed size
                    w, h = node_sizes.get(vid, (target_side, int(target_side * (timg.height / max(1, timg.width)))))
                    timg = timg.resize((int(w), int(h)), resample=Image.LANCZOS)
                    # center
                    tx = x - timg.width//2
                    ty = y - timg.height//2
                    img.paste(timg, (tx, ty))
                except Exception:
                    pass
        out_path = os.path.join(save_dir, "video_web.png")
        img.save(out_path, "PNG")
        # Also save a snapshot of each iteration into growing_graphs/
        try:
            existing = [name for name in os.listdir(snapshots_dir) if name.lower().endswith(".png")]
            snap_path = os.path.join(snapshots_dir, f"graph_{len(existing):06d}.png")
            img.save(snap_path, "PNG")
        except Exception:
            pass
    # Load existing tree/state if present
    if os.path.exists(tree_path):
        try:
            with open(tree_path, "r", encoding="utf-8") as f:
                tree_root = json.load(f)
        except Exception:
            tree_root = {"url": start_url, "title": "", "clip": None, "priority": False, "children": []}
    else:
        tree_root = {"url": start_url, "title": "", "clip": None, "priority": False, "children": []}
    prev_state = _load_state()
    visited_ids: set[str] = set((prev_state or {}).get("visited_ids") or [])
    queued_ids: set[str] = set((prev_state or {}).get("queued_ids") or [])
    saved_ids: set[str] = set((prev_state or {}).get("saved_ids") or [])
    video_state: dict[str, dict] = (prev_state or {}).get("video_state") or {}
    queue = deque((prev_state or {}).get("queue") or [{"url": start_url, "path": []}])
    if (prev_state or {}).get("pages_visited"):
        pages_visited = int(prev_state["pages_visited"])
    while queue and not stop_flag["stop"] and (max_seconds is None or (time.monotonic() - start_time) < max_seconds) and (max_pages is None or pages_visited < max_pages):
        # Check folder size limit before processing next item
        if max_bytes is not None and _dir_size_bytes(save_dir) >= max_bytes:
            print("Reached target folder size limit. Stopping crawl.")
            break
        frame = queue.popleft()
        url = frame["url"]
        path_indices = frame["path"]
        print(f"\n--- Video {pages_visited} / {max_pages} ---")
        print(f"Visiting: {url}")
        html, effective_url = get_page_content(session, url)
        if not html:
            print("Failed to load video page; skipping.")
            continue
        # Current video id (allow revisits to backfill unexplored children)
        current_id = _extract_video_id(effective_url or url)
        pages_visited += 1
        # Current title
        current_title = _get_video_title_via_html(html)
        # Save middle clip for the current video (skip if already saved)
        page_dir = _path_to_dir(save_dir, path_indices)
        os.makedirs(page_dir, exist_ok=True)
        clip_name = f"clip_{pages_visited:02d}"
        # Mark priority by title/url keywords
        url_lc = (effective_url or "").lower()
        title_lc = (current_title or "").lower()
        is_priority = any(k in url_lc for k in PRIORITY_URL_KEYWORDS) or any(p in title_lc for p in PRIORITY_TEXT_PHRASES)
        ok = True
        if current_id and current_id not in saved_ids:
            ok = _download_middle_clip_with_ytdlp(effective_url, page_dir, clip_name)
            if ok and current_id:
                saved_ids.add(current_id)
        if not ok:
            print("Could not save clip for this video.")
        # Update JSON tree for this node
        node = _ensure_tree_node(tree_root, path_indices)
        node["url"] = effective_url or url
        node["id"] = current_id
        node["title"] = current_title
        node["priority"] = bool(is_priority)
        if ok:
            node["clip"] = os.path.relpath(os.path.join(page_dir, f"{clip_name}.mp4"), save_dir)
        _write_tree(tree_root)
        # Update WEB nodes with current video and clip; draw after children processed
        _update_web_node(current_id, effective_url or url, current_title, node.get("clip"))
        # Update metadata (title and description) for current video
        if current_id and (current_id not in video_metadata or not video_metadata[current_id].get("description")):
            md = _get_video_metadata_via_ytdlp(effective_url or url)
            entry = video_metadata.get(current_id, {})
            entry["id"] = current_id
            entry["url"] = effective_url or url
            entry["title"] = md.get("title") or current_title or entry.get("title") or ""
            entry["description"] = md.get("description") or entry.get("description") or ""
            if md.get("channel"):
                entry["channel"] = md.get("channel")
            video_metadata[current_id] = entry
            _write_metadata()
        # Check folder size limit after saving parent clip
        if max_bytes is not None and _dir_size_bytes(save_dir) >= max_bytes:
            print("Reached target folder size limit. Stopping crawl.")
            _save_state()
            break
        if current_id:
            visited_ids.add(current_id)
        # Do not stop on priority; just note it and continue traversal
        if is_priority:
            print("Priority video encountered; continuing traversal.")
            _write_web()
            _render_web_image()
        # Extract recommended videos (HTML -> yt-dlp -> search fallback)
        recos = _get_recommended_videos_from_html(html)
        if not recos:
            recos = _get_recommended_videos_via_ytdlp(effective_url)
        if not recos:
            recos = _search_videos_via_ytdlp(current_title, limit=8)
        # Merge into per-video state and choose next two unsaved/unqueued children
        if current_id:
            state = video_state.setdefault(current_id, {"url": effective_url or url, "title": current_title, "recos": [], "order": [], "cursor": 0})
            # Merge new recos into state by vid
            existing = {r["vid"] for r in state["recos"]}
            for ru, rt in recos:
                rv = _extract_video_id(ru)
                if not rv or rv in existing:
                    continue
                state["recos"].append({"url": ru, "title": rt, "vid": rv})
            # Selection no longer uses order/cursor; keep only recos
        # Cross-link: if this video's related list contains any existing nodes, add edges (doesn't count as the two new videos)
        if current_id and recos:
            nodes_map = web.get("nodes", {})
            for ru, rt in recos:
                rv = _extract_video_id(ru)
                if not rv or rv == current_id:
                    continue
                if rv in nodes_map:
                    _add_web_edge(current_id, rv)
            _write_web()
            _render_web_image()
        # Update diversity memory
        cur_meta = video_metadata.get(current_id, {})
        if cur_meta.get("channel"):
            recent_channels.append(cur_meta["channel"])
        if not seed_tokens:
            seed_tokens = _normalize_tokens(cur_meta.get("title", "") + " " + cur_meta.get("description", ""))

        # Pick candidates: strictly from this video's related list for THIS video
        candidates = []
        if current_id and current_id in video_state:
            state = video_state[current_id]
            # Filter only items not yet saved/queued and not the same video
            for r in state["recos"]:
                v = r["vid"]
                if not v or v == current_id or v in saved_ids or v in queued_ids:
                    continue
                candidates.append((r["url"], r["title"]))
        else:
            # Fallback if no id/state
            candidates = _dedupe_and_filter_recos(recos, current_id, saved_ids, queued_ids)
        # Choose two with diversity (least-similar + channel/seed penalties)
        cur_meta = video_metadata.get(current_id, {})
        cur_desc = cur_meta.get("description") or ""
        cur_channel = cur_meta.get("channel")
        ranked = _select_diverse_with_priority(
            candidates,
            current_title,
            cur_desc,
            cur_channel,
            list(recent_channels) if 'recent_channels' in locals() else [],
            video_metadata,
            seed_tokens if 'seed_tokens' in locals() else set(),
        )
        # For each child: save its clip immediately, then queue it for expansion
        for idx, (child_url, _) in enumerate(ranked):
            child_path = path_indices + [idx]
            child_vid = _extract_video_id(child_url)
            # Ensure child dir and node
            child_dir = _path_to_dir(save_dir, child_path)
            os.makedirs(child_dir, exist_ok=True)
            child_node = _ensure_tree_node(tree_root, child_path)
            child_node["url"] = child_url
            child_node["id"] = child_vid
            # Save child clip now if not already saved
            if child_vid and child_vid not in saved_ids:
                child_clip_name = f"clip_child_{pages_visited:02d}_{idx}"
                child_ok = _download_middle_clip_with_ytdlp(child_url, child_dir, child_clip_name)
                if child_ok:
                    saved_ids.add(child_vid)
                    child_node["clip"] = os.path.relpath(os.path.join(child_dir, f"{child_clip_name}.mp4"), save_dir)
                    _write_tree(tree_root)
            # Update WEB with child and edge
            _update_web_node(child_vid, child_url, "", child_node.get("clip"))
            _add_web_edge(current_id, child_vid)
            # Metadata for child (do not block branching if it fails)
            if child_vid and child_vid not in video_metadata:
                md = _get_video_metadata_via_ytdlp(child_url)
                video_metadata[child_vid] = {
                    "id": child_vid,
                    "url": child_url,
                    "title": md.get("title") or "",
                    "description": md.get("description") or "",
                    "channel": md.get("channel") or "",
                }
                _write_metadata()
            # Queue for expansion if not already queued/visited
            if child_vid:
                if child_vid in visited_ids or child_vid in queued_ids:
                    continue
                queued_ids.add(child_vid)
            queue.append({"url": child_url, "path": child_path})
            # Check size limit after each child save/queue
            if max_bytes is not None and _dir_size_bytes(save_dir) >= max_bytes:
                print("Reached target folder size limit. Stopping crawl.")
                _write_tree(tree_root)
                _write_web()
                _render_web_image()
                _save_state()
                queue.clear()
                break
        _write_tree(tree_root)
        _write_web()
        _render_web_image()
        _save_state()
    print(f"\nYouTube crawl finished. Visited {pages_visited} videos. Clips saved under '{save_dir}'.")
## removed legacy HTML image crawler

# --- Start the crawler ---
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="YouTube crawler that saves middle clips and builds a recommendation tree.")
    parser.add_argument("start", nargs="?", default="https://www.youtube.com/watch?v=ISJceGn6OYU", help="Starting YouTube watch URL")
    parser.add_argument("--restart", action="store_true", help="Delete existing videos state and restart fresh")
    parser.add_argument("--max-pages", type=int, default=None, help="Optional max videos to visit (default: unlimited until 'q')")
    parser.add_argument("--max-seconds", type=int, default=None, help="Optional time limit seconds (default: unlimited until 'q')")
    parser.add_argument("--max-size", type=str, default=None, help="Stop when 'videos' folder reaches this size (e.g., 500MB, 2GB)")
    args = parser.parse_args()

    videos_dir = os.path.join(os.getcwd(), "videos")
    if args.restart and os.path.exists(videos_dir):
        print("Restart requested: deleting existing 'videos' directory...")
        try:
            shutil.rmtree(videos_dir)
        except Exception as e:
            print(f"Failed to remove videos directory: {e}")

    # Run YouTube crawler until you press 'q' + Enter, or until limits if provided
    def _parse_size_to_bytes(s: str):
        if not s:
            return None
        s = s.strip().lower()
        units = {
            "b": 1,
            "kb": 1024,
            "mb": 1024**2,
            "gb": 1024**3,
            "tb": 1024**4,
        }
        # Extract number and unit
        num = ""
        unit = ""
        for ch in s:
            if ch.isdigit() or ch == ".":
                num += ch
            elif ch.isalpha():
                unit += ch
        try:
            val = float(num) if num else 0.0
        except Exception:
            val = 0.0
        if not unit:
            mul = 1
        else:
            mul = units.get(unit, 1)
        return int(val * mul)
    max_bytes = _parse_size_to_bytes(args.max_size)
    start_crawl_youtube(args.start, max_pages=args.max_pages, max_seconds=args.max_seconds, max_bytes=max_bytes)
    start_crawl_youtube(args.start, max_pages=args.max_pages, max_seconds=args.max_seconds, max_bytes=max_bytes)