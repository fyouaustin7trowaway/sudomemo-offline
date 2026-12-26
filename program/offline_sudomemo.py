#!/usr/bin/env python3
"""Offline Sudomemo: a copy of Sudomemo you can browse without the internet.

This file is the program. People open it with one of the "Start Offline Sudomemo" files in the
folder around it, which also fetch what it needs. Started on its own (py -3 offline_sudomemo.py),
it makes that folder, "Offline Sudomemo", next to itself.

* One library holds every creator you add: Flipnotes (.mp4 with memo+), stars,
  comments, profile pictures, channels, songs, ranks, and the Flipnotes in their
  playlists and on their shelves, whoever made them.
* Whole channels can be saved too, 100 Flipnotes at a time, and all channels of a category,
  such as every Weekly Topic there ever was.
* Sudomemo's news: every article since 2014, with its pictures.
* Browse, sort (hot, most stars, newest, plays ...), filter by channel, search.
* Creators who are not in the library link to sudomemo.net, with a button to add them.
* Every page shows when it was archived; updating keeps the older numbers to compare.
* Libraries can be merged with ones other people made with this program.
* Original Flipnote files (.ppm) come from the .S2R file that RexiMemo's Firefox
  add-on exports for you. This program never asks for a password.

Commands (the pages in the browser do all of this too):
    offline_sudomemo.py add <address of a profile, channel, category, playlist, Flipnote or the news> ...
    offline_sudomemo.py update [FSID ...]
    offline_sudomemo.py merge <library folder or .zip> ...
    offline_sudomemo.py ppm <file.S2R> ...
    offline_sudomemo.py export <file.zip>
    offline_sudomemo.py export <file.zip> <address of a creator or Flipnote> ...
    offline_sudomemo.py cancel    (forget everything that was still to be done)
Options: --library FOLDER   --port NUMBER   --no-browser
         --all  (with add: whole channels, not only their newest 100 Flipnotes, and
                the Flipnotes shown in the news)

It only reads pages any visitor can see, at an unhurried pace, says its own name,
obeys Sudomemo's robots.txt, and waits whenever Sudomemo asks for a break. Needs Python 3.9 or newer, and nothing to be installed.
"""

from __future__ import annotations

import argparse
import functools
import gzip
import hashlib
import html
import http.client
import json
import os
import re
import secrets
import shutil
import sqlite3
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.parse
import urllib.request
import webbrowser
import zipfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

if sys.version_info < (3, 9):
    raise SystemExit("Offline Sudomemo needs Python 3.9 or newer: https://www.python.org/downloads/")

VERSION = "1.10"
ORIGIN = "https://www.sudomemo.net"
HOSTS = {"www.sudomemo.net", "sudomemo.net"}
CDN_HOSTS = {"stackpath.bootstrapcdn.com", "cdn.jsdelivr.net"}  # where the site's own styles come from
AGENT = "OfflineSudomemo"
USER_AGENT = f"{AGENT}/{VERSION} (personal offline archive)"
STAR_COLORS = ("purple", "blue", "red", "green", "yellow")
WEEKLY = 8          # the category of the Weekly Topics; only the current one is in the channel directory
CATEGORY_NAMES = {1: "Art", 2: "Genres", 3: "Topics", 4: "Roleplays", 5: "Fandoms", 6: "Resources",
                  7: "Personal", 8: "Weekly Topics"}
PAGE_GAP = 1.25     # seconds between two pages
NOTE_GAP = 2.7      # seconds between two pages of Flipnotes: Sudomemo lets a visitor open about 24 of them a minute ...
NOTE_BURST = 6      # ... and 15 at once after a quiet time, of which this takes fewer, because someone may be browsing there too
SITE_GAP = 0.5      # seconds between any two requests, star lookups included
FILE_GAP = 0.1      # seconds between two videos or pictures
PART = 100          # Flipnotes of a channel or a long playlist that are saved in one go
LISTED = 4800       # as many Flipnotes of a channel Sudomemo lists, in each of its two orders
DIRECTORY_DAYS = 7  # the channel directory is read again after this long
DB_NAME = "library.sqlite3"
SCHEMA_VERSION = 1


class Problem(Exception):
    """Something to tell the user in plain words."""


class Missing(Problem):
    """A page that does not exist or is not public."""


class Paused(Problem):
    """Stopped early, by the user or because nothing more can be read now. Everything saved is kept."""


class Refused(Problem):
    """One page that Sudomemo keeps refusing, while others may still work."""


class Later(Exception):
    """A job did a part of its work. It goes on when the others that are waiting had their turn."""


class Asking(Exception):
    """A job that needs an answer before it goes on."""


# ----------------------------------------------------------------- basics

def esc(value) -> str:
    return html.escape(str("" if value is None else value), quote=True)


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def parse_time(value) -> datetime | None:
    try:
        moment = datetime.fromisoformat(str(value or ""))
    except ValueError:
        return None
    if not 1970 < moment.year < 2200:  # not a date anyone meant
        return None
    return moment if moment.tzinfo else moment.replace(tzinfo=timezone.utc)


def shown_time(value) -> str:
    """An archive date in this computer's time zone: '24 December 2026, 03:41'."""
    moment = parse_time(value)
    return f"{moment.astimezone():%d %B %Y, %H:%M}".lstrip("0") if moment else "an unknown date"


class Log:
    """What appears in the black window is also kept in log.txt, with the time, for finding out later what went wrong."""

    path: Path | None = None
    guard = threading.Lock()

    @classmethod
    def begin(cls, folder: Path) -> None:
        cls.path = folder / "log.txt"
        try:
            if cls.path.stat().st_size > 400_000:  # keep the newer half
                cls.path.write_bytes(cls.path.read_bytes()[-200_000:].split(b"\n", 1)[-1])
        except OSError:
            pass
        log(f"Offline Sudomemo {VERSION} was started")


def log(text: str) -> None:
    """Only for log.txt."""
    if Log.path is not None:
        with Log.guard:
            try:
                with open(Log.path, "a", encoding="utf-8", errors="replace") as out:
                    out.write(f"{datetime.now():%Y-%m-%d %H:%M:%S} {text.strip()}\n")
            except OSError:
                pass  # another program has it open, or the disk is full


def say(text: str) -> None:
    print(text)
    log(text)


def clock(moment: float) -> str:
    """When something goes on, in this computer's time: 'at 14:05', or 'on 25 December at 14:05' when that is not today."""
    then = datetime.fromtimestamp(moment)
    return (f"on {then.day} {then:%B} " if then.date() != datetime.now().date() else "") + f"at {then:%H:%M}"


def site_time(value, with_clock: bool = True) -> str:
    """An upload date the way Sudomemo writes it: 'Oct 30th, 2024 23:54:48'."""
    moment = parse_time(value)
    if not moment:
        return ""
    day = moment.day
    suffix = "th" if 10 <= day % 100 <= 20 else {1: "st", 2: "nd", 3: "rd"}.get(day % 10, "th")
    text = f"{moment:%b} {day}{suffix}, {moment.year}"
    return f"{text} {moment:%H:%M:%S}" if with_clock and len(str(value)) > 10 else text


def number(value) -> int | None:
    """'3,506' -> 3506; None when there is no number."""
    match = re.search(r"-?\d[\d,. ]*", str(value if value is not None else ""))
    return int(re.sub(r"\D", "", match.group(0)) or 0) * (-1 if match.group(0).startswith("-") else 1) if match else None


def count(value) -> str:
    return f"{int(value or 0):,}"


def plural(amount: int, word: str) -> str:
    return f"{amount:,} {word}{'' if amount == 1 else 's'}"


FSID = re.compile(r"[0-9A-F]{16}")
FLIPNOTE = re.compile(r"[0-9A-F]{6}_[0-9A-Z]{6,20}_[0-9]{3}")
DIGITS = re.compile(r"[0-9]{1,24}")
NEWS = re.compile(r"[0-9A-Za-z_-]{1,100}")
GROUP = re.compile(r"[0-9a-f]{16}")
PICTURE = re.compile(r"[0-9A-Za-z_]{4,48}(?:-[0-9a-f]{8})?")


def fsid_in(value) -> str:
    """The FSID in '0123456789ABCDEF', '...@DSi' or a profile address; '' when there is none."""
    match = re.search(r"(?<![0-9A-Fa-f])[0-9A-Fa-f]{16}(?![0-9A-Fa-f])", str(value or ""))
    return match.group(0).upper() if match else ""


def things_in(text) -> list[tuple[str, str]]:
    """What someone pasted -> [(kind of job, what)]: addresses of profiles, channels, categories of channels, playlists,
    Flipnotes and news, or FSIDs."""
    found = []
    for word in re.split(r"[\s,;\"'<>]+", str(text or "")):
        path = re.split(r"[?#]", word)[0]
        if re.search(r"(?:sudomemo\.net|^)/news/?$", path):
            found.append(("news", ""))
            continue
        if news_id(path):
            found.append(("news", news_id(path)))
            continue
        for kind, pattern in (("channel", r"/channel/(\d{1,24})(?!\d)"), ("playlist", r"/playlist/(\d{1,24})(?!\d)"),
                              ("section", r"/categories/(\d{1,4})(?!\d)"),
                              ("flipnote", r"(?:/watch/|^)([0-9A-Fa-f]{6}_[0-9A-Za-z]{6,20}_[0-9]{3})(?![0-9A-Za-z])")):
            match = re.search(pattern, path)
            if match:
                found.append((kind, match.group(1).upper()))
                break
        else:
            if fsid_in(path):
                found.append(("creator", fsid_in(path)))
    return list(dict.fromkeys(found))


def things_in_file(path: Path) -> list[tuple[str, str]]:
    """The same for a text file or a saved web page. Every page of Sudomemo has the news and the categories in its menu,
    so those only count in a list someone wrote."""
    found = things_in(path.read_text(encoding="utf-8", errors="replace"))
    if path.suffix.lower() != ".txt":
        found = [(kind, target) for kind, target in found if kind not in ("news", "section")]
    if not found:
        raise Problem(f"{path.name} has no Sudomemo profile or page links in it.")
    return found


def news_id(url: str) -> str:
    """'weekly12202026' from the address of a news article; '' for anything else."""
    return id_in(r"(?:^|sudomemo\.net)/news/([0-9A-Za-z_-]{1,100})\.html?$", re.split(r"[?#]", url or "")[0])


# Letters people use in names because they look like another letter. Sudomemo's search matches
# these too: searching 'Austin' finds 'ÄuらtÎn'.
_LOOKALIKES = {
    "a": "аαᴀɑƛムﾑ卂", "b": "вьъβʙ乃ᵇ", "c": "сϲᴄ¢匚⊂", "d": "ԁᴅ∂đð", "e": "еєɛεᴇ€ǝヨ乇",
    "f": "ғƒꜰチ", "g": "ɢɡց", "h": "нһʜん卄", "i": "іıιɪ¡エｴ", "j": "јʝᴊʲ", "k": "кκᴋ", "l": "ʟℓłレﾚ",
    "m": "мᴍ爪", "n": "пηɴסּ几", "o": "оοσᴏøロ口の○◯●◎⊙", "p": "рρᴘþ卩", "q": "ԛϙ", "r": "гʀя尺",
    "s": "ѕꜱ$§丂ら", "t": "тτᴛ†ナイ七", "u": "υцᴜµひ凵", "v": "νᴠ√", "w": "ωшщᴡ山", "x": "хχ×メﾒ乂",
    "y": "уγʏ¥ㄚﾘ", "z": "ᴢžʐ乙",
}
_FOLD = {ord(symbol): letter for letter, symbols in _LOOKALIKES.items() for symbol in symbols}


def fold(value) -> str:
    """Text reduced for searching: no case, accents or fancy letters."""
    text = unicodedata.normalize("NFKC", str(value or "")).translate(_FOLD)
    text = unicodedata.normalize("NFKD", text).casefold()
    text = "".join(letter for letter in text if not unicodedata.combining(letter)).translate(_FOLD)
    return " ".join(text.split())


def hot_score(stars, uploaded, archived_at) -> float:
    """How hot a Flipnote was when it was archived: its stars, fading with its age at that moment."""
    start, end = parse_time(uploaded), parse_time(archived_at)
    hours = max(1.0, (end - start).total_seconds() / 3600) if start and end else 24 * 3650.0
    return round(1e6 * float(stars or 0) / (hours + 2) ** 1.5, 6)


# ------------------------------------------------------- reading web pages
# A small page reader on top of Python's own HTML parser, so nothing needs installing.

_VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}
_IMPLIED = {"li": ({"li"}, {"ul", "ol"}), "option": ({"option"}, {"select"}), "tr": ({"tr"}, {"table"}),
            "td": ({"td", "th"}, {"tr", "table"}), "th": ({"td", "th"}, {"tr", "table"})}


class Node:
    __slots__ = ("tag", "attrs", "nodes", "parent")

    def __init__(self, tag: str, attrs: dict | None = None, parent: "Node | None" = None):
        self.tag, self.attrs, self.nodes, self.parent = tag, attrs or {}, [], parent

    def get(self, name: str, default: str = "") -> str:
        return self.attrs.get(name, default)

    def walk(self):
        stack = [node for node in reversed(self.nodes) if isinstance(node, Node)]
        while stack:
            node = stack.pop()
            yield node
            stack.extend(child for child in reversed(node.nodes) if isinstance(child, Node))

    def all(self, selector: str) -> list["Node"]:
        steps = _selector(selector)
        return [node for node in self.walk() if _matches(node, steps, len(steps) - 1)]

    def one(self, selector: str) -> "Node | None":
        steps = _selector(selector)
        return next((node for node in self.walk() if _matches(node, steps, len(steps) - 1)), None)

    def text(self) -> str:
        parts, stack = [], list(reversed(self.nodes))
        while stack:
            node = stack.pop()
            if isinstance(node, str):
                parts.append(node)
            elif node.tag not in ("script", "style"):
                parts.append(" ")
                stack.extend([" "] + list(reversed(node.nodes)))
        return " ".join("".join(parts).split())

    def own_text(self) -> str:
        return " ".join("".join(node for node in self.nodes if isinstance(node, str)).split())

    def inner(self) -> str:
        return "".join(esc(node) if isinstance(node, str) else node.outer() for node in self.nodes)

    def outer(self) -> str:
        attrs = "".join(f' {name}="{esc(value)}"' for name, value in self.attrs.items())
        return f"<{self.tag}{attrs}>" if self.tag in _VOID else f"<{self.tag}{attrs}>{self.inner()}</{self.tag}>"


@functools.lru_cache(maxsize=512)
def _selector(text: str) -> tuple:
    """'ul.commentlist > li[data-comment-id]' -> matching steps. Supports tag, #id, .class, [attr], [attr^=x]."""
    steps, child = [], False
    for token in text.split():
        if token == ">":
            child = True
            continue
        tag = re.match(r"[a-zA-Z0-9-]*", token).group(0).lower()
        ids = re.findall(r"#([\w-]+)", token.split("[")[0])
        classes = re.findall(r"\.([\w-]+)", token.split("[")[0])
        attrs = [(name, operator, value.strip("\"'")) for name, operator, value in
                 re.findall(r"\[([\w-]+)(?:([\^$*]?=)([^\]]*))?\]", token)]
        steps.append((child, tag, tuple(ids), frozenset(classes), tuple(attrs)))
        child = False
    return tuple(steps)


def _matches(node: Node, steps: tuple, index: int) -> bool:
    child, tag, ids, classes, attrs = steps[index]
    if node.tag == "#root" or (tag and node.tag != tag) or any(node.get("id") != wanted for wanted in ids):
        return False
    if classes and not classes <= set(node.get("class").split()):
        return False
    for name, operator, wanted in attrs:
        if name not in node.attrs:
            return False
        value = node.get(name)
        if ((operator == "=" and value != wanted) or (operator == "^=" and not value.startswith(wanted))
                or (operator == "$=" and not value.endswith(wanted)) or (operator == "*=" and wanted not in value)):
            return False
    if index == 0:
        return True
    parent = node.parent
    if child:
        return parent is not None and _matches(parent, steps, index - 1)
    while parent is not None:
        if _matches(parent, steps, index - 1):
            return True
        parent = parent.parent
    return False


class _Builder(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = self.open = Node("#root")

    def handle_starttag(self, tag, attrs):
        if tag in _IMPLIED:
            closes, stop = _IMPLIED[tag]
            node = self.open
            while node is not None and node.tag not in stop:
                if node.tag in closes:
                    self.open = node.parent
                    break
                node = node.parent
        node = Node(tag, {name: value or "" for name, value in attrs}, self.open)
        self.open.nodes.append(node)
        if tag not in _VOID:
            self.open = node

    def handle_startendtag(self, tag, attrs):
        self.open.nodes.append(Node(tag, {name: value or "" for name, value in attrs}, self.open))

    def handle_endtag(self, tag):
        node = self.open
        while node is not None and node.tag != tag:
            node = node.parent
        if node is not None and node.parent is not None:
            self.open = node.parent

    def handle_data(self, data):
        self.open.nodes.append(data)


def parse_html(source: str) -> Node:
    builder = _Builder()
    builder.feed(source)
    builder.close()
    return builder.root


_KEEP_TAGS = {"p", "br", "b", "strong", "i", "em", "u", "s", "small", "ul", "ol", "li", "blockquote", "code", "a", "span"}
_DROP_TAGS = {"script", "style", "iframe", "object", "embed", "template", "noscript", "svg", "math", "form", "button",
              "input", "textarea", "select", "link", "meta", "base", "title", "head"}


def clean_html(source: str, link=None) -> str:
    """Someone's text with only simple formatting left. ``link`` turns an address into (href, is external)."""
    def write(node) -> str:
        if isinstance(node, str):
            return esc(node)
        if node.tag in _DROP_TAGS:
            return ""
        body = "".join(write(child) for child in node.nodes)
        if node.tag == "br":
            return "<br>"
        if node.tag == "a":
            href, external = (link or web_link)(node.get("href"))
            if not href:
                return body
            extra = ' target="_blank" rel="noopener noreferrer"' if external else ""
            return f'<a class="theme-link" href="{esc(href)}"{extra}>{body}</a>'
        return f"<{node.tag}>{body}</{node.tag}>" if node.tag in _KEEP_TAGS else body
    return "".join(write(node) for node in parse_html(source or "").nodes)


def web_link(href: str) -> tuple[str, bool]:
    """An address made absolute; ('', True) for anything that is not an ordinary web link."""
    try:
        full = urllib.parse.urljoin(ORIGIN + "/", (href or "").strip())
        return (full, True) if urllib.parse.urlsplit(full).scheme in ("http", "https") else ("", True)
    except ValueError:
        return "", True


# --------------------------------------------- what Sudomemo's pages contain

def absolute(url: str) -> str:
    return urllib.parse.urljoin(ORIGIN + "/", (url or "").strip())


def id_in(pattern: str, url: str) -> str:
    match = re.search(pattern, url or "")
    return match.group(1) if match else ""


def watch_id(url: str) -> str:
    found = id_in(r"/watch/([0-9A-Za-z_]+)", url).upper()
    return found if FLIPNOTE.fullmatch(found) else ""


def picture_ref(url: str) -> dict:
    """A profile picture or thumbnail address -> whose it is, a short name to store it under, and its memo+ code."""
    match = re.search(r"/thumbframe/([0-9A-Fa-f]{16})/([0-9A-Za-z_]{4,48})\.(?:png|gif)", url or "")
    if not match:
        return {"fsid": "", "key": "", "url": ""}
    code = id_in(r"[?&]mplus=([0-9a-f]{8,64})", url)
    address = f"{ORIGIN}/theatre_assets/images/dynamic/thumbframe/{match.group(1)}/{match.group(2)}.png"
    return {"fsid": match.group(1).upper(), "key": match.group(2) + (f"-{code[:8]}" if code else ""),
            "url": address, "code": code}


def icon_of(node: Node | None) -> str:
    """The Font Awesome / Sudomemo icon classes inside a page part, e.g. 'fas fa-fw fa-heart'."""
    icon = node.one("i") if node else None
    return " ".join(re.findall(r"(?<![\w-])(?:fa[a-z]?|sf)(?:-[\w-]+)?(?![\w-])", icon.get("class"))) if icon else ""


def user_title(node: Node | None) -> tuple[str, str]:
    """('Elder', 'silver') from Sudomemo's coloured user titles."""
    badge = node.one(".sm-user-title") if node else None
    if badge is None:
        return "", ""
    tone = [name for name in re.findall(r"sm-user-title--([\w-]+)", badge.get("class")) if name != "token"]
    return badge.text(), tone[0] if tone else ""


def is_plus(node: Node | None) -> bool:
    return node is not None and any("plus_badge" in image.get("src") for image in node.all("img"))


def read_tile(item: Node) -> dict | None:
    """One Flipnote in a grid."""
    link = item.one("a.thumb-container") or item.one("a[href^=/watch/]")
    flipnote = watch_id(link.get("href")) if link else ""
    if not flipnote:
        return None
    owner = item.one(".username a[href^=/user/]")
    image = item.one("img.thumb")
    face = item.one("img.flipnote-profile-image")
    stars = item.one(".starcount")
    badges = " ".join(badge.get("src") for badge in item.all(".flipnote-item-badge img"))
    picture = picture_ref(image.get("src") if image else "")
    return {"id": flipnote, "title": link.get("title") or (image.get("alt") if image else ""),
            "fsid": fsid_in(owner.get("href")) if owner else picture["fsid"], "name": owner.text() if owner else "",
            "avatar": picture_ref(face.get("src") if face else ""), "stars": number(stars.text()) or 0 if stars else 0, "memo_plus": int("icon-mplus" in badges),
            "spinoff": int("icon-spinoff" in badges), "code": picture.get("code", "")}


def read_tiles(root: Node | None) -> list[dict]:
    return [tile for tile in map(read_tile, root.all("li.flipnote-list-item")) if tile] if root else []


def next_page(doc: Node, page: int) -> bool:
    """True when the page has a button leading to page ``page`` + 1."""
    wanted = re.compile(rf"(?:'page',\s*|[?&]page=){page + 1}(?!\d)")
    return any(wanted.search(node.get("onclick")) or wanted.search(node.get("href"))
               for node in doc.walk() if node.tag in ("a", "button"))


def read_profile(doc: Node, fsid: str) -> dict:
    head = doc.one(".profile-head")
    if head is None or head.one(".profile-username") is None:
        raise Missing(f"Sudomemo shows no public Creator's Room for {fsid}.")
    name = head.one(".profile-username")
    title, title_tone = user_title(head)
    tagline = head.one(".profile-tagline")
    image = head.one(".profile-image img")
    info = {"fsid": fsid, "name": name.own_text() or name.text(), "username": "", "title": title, "title_tone": title_tone,
            "tagline": tagline.text() if tagline else "", "plus": int(is_plus(name)),
            "avatar": picture_ref(image.get("src") if image else ""), "stars": {}, "rank": None, "rank_delta": None}
    data = {"stats": [], "shelves": [], "playlists": [], "trophies": [], "flags": [], "links": [], "theme": {}}
    for item in doc.all("#profile-stats li"):
        cells = [node for node in item.nodes if isinstance(node, Node)]
        if len(cells) < 2:
            continue
        label, value = cells[0].text(), cells[1]
        delta = value.one(".rank-delta")
        entry = {"label": label, "icon": icon_of(cells[0]), "text": value.text()}
        if delta is not None:
            info["rank_delta"] = number(delta.text().replace("−", "-"))
            entry["text"] = value.own_text()
        key = {"rank": "rank", "flipnotes": "listed", "views": "views", "downloads": "downloads",
               "following": "following", "followers": "followers"}.get(label.lower())
        if key:
            info[key] = number(entry["text"])
        for star in value.all(".star-span"):
            color = id_in(r"starcolor-(\w+)", star.get("class"))
            if color in STAR_COLORS:
                info["stars"][color] = number(star.text()) or 0
        theme = value.one(".profile-theme-thumbnail")
        if theme is not None:
            data["theme"] = {"name": theme.get("alt"), "image": theme.get("src")}
        data["stats"].append(entry)
    for shelf in doc.all(".profile-shelf"):
        header = shelf.one(".card-title")
        creators = [{"fsid": fsid_in(card.get("href")), "name": card.text() or card.one("img").get("alt"),
                     "avatar": picture_ref(card.one("img").get("src") if card.one("img") else "")}
                    for card in shelf.all("a.creator-card")]
        playlists = [{"id": id_in(r"/playlist/(\d+)", card.get("href")), "name": (card.one(".playlist-card-title") or card).text(),
                      "stack": [{"fsid": ref["fsid"], "id": ref["key"].split("-")[0], "code": ref.get("code", "")}
                                for ref in (picture_ref(image.get("src")) for image in card.all("img")) if FLIPNOTE.fullmatch(ref["key"].split("-")[0])]}
                     for card in shelf.all("a.playlist-card")]
        data["shelves"].append({"title": header.text() if header else "", "icon": icon_of(header),
                                "creators": [card for card in creators if card["fsid"]], "tiles": read_tiles(shelf),
                                "playlists": [card for card in playlists if card["id"]]})
    for card in doc.all("div.card"):
        header = card.one(".card-title")
        badges = card.all("ul.profile-trophy-list img")
        if header is not None and badges:
            data["trophies"].append({"title": header.text(), "icon": icon_of(header), "items": [
                {"image": badge.get("src"), "title": badge.get("title") or badge.get("alt")} for badge in badges]})
    for link in doc.all("a.profile-playlist"):
        playlist = id_in(r"/playlist/(\d+)", link.get("href"))
        if playlist:
            data["playlists"].append({"id": playlist, "name": link.text()})
    flags = doc.one(".star-country-index")
    data["flags_text"] = flags.text() if flags else ""
    data["flags"] = [{"code": item.get("data-country-code").lower(), "name": item.get("data-country-name")}
                     for item in doc.all("ul.star-country-flag li") if re.fullmatch(r"[A-Za-z]{2}", item.get("data-country-code"))]
    for link in doc.all(".profile-details a"):
        address, _external = web_link(link.get("href"))
        if address:
            data["links"].append({"url": address, "text": link.text(), "icon": icon_of(link.parent)})
    info["data"] = data
    return info


def read_comments(doc: Node) -> list[dict]:
    """The comments on one page. A pinned one is listed twice, on top and in its place; it is returned once."""
    comments, seen = [], set()
    for item in doc.all("ul.commentlist li[data-comment-id]"):
        if item.get("data-comment-id") in seen:
            continue
        seen.add(item.get("data-comment-id"))
        author, name = item.one("a.comment-user-avatar") or item.one("a[href^=/user/]"), item.one("span.name")
        title, tone = user_title(item)
        stamp = item.one(".comment-timestamp span")
        body = item.one(".comment-container")
        text = body.one(".comment-text") if body else None
        drawn = next((image for image in body.all("img") if "/dynamic/comment/" in image.get("src")), None) if body else None
        reply = body.one(".comment-reply-indicator") if body else None
        note = "" if text is not None or drawn is not None or body is None else body.text()  # e.g. a deleted comment
        comments.append({
            "id": int(item.get("data-comment-id")) if DIGITS.fullmatch(item.get("data-comment-id")) else 0,
            "fsid": fsid_in(author.get("href")) if author else "", "name": name.text() if name else "",
            "title": title, "title_tone": tone,
            "avatar": picture_ref(author.one("img").get("src") if author and author.one("img") else ""),
            "at": (stamp.get("title") or stamp.text()).replace(" ", "T", 1) if stamp else "",
            "text": text.inner().strip() if text else esc(note),
            "drawn_url": absolute(drawn.get("src")) if drawn is not None else "",
            "drawn_alt": " ".join(drawn.get("alt").split()) if drawn is not None else "",
            "reply_to": (reply.one("strong") or reply).text() if reply else "",
            "pinned": int("pinned-comment" in item.get("class").split()),
        })
    return [comment for comment in comments if comment["id"]]


def _upload_time(text: str) -> str:
    match = re.search(r"([A-Z][a-z]{2})[a-z]* (\d{1,2})(?:st|nd|rd|th),? (\d{4})(?: (\d{2}:\d{2}:\d{2}))?", text)
    if not match:
        return ""
    clock = match.group(4) or "00:00:00"
    try:
        return datetime.strptime(f"{match.group(1)} {match.group(2)} {match.group(3)} {clock}", "%b %d %Y %H:%M:%S").isoformat()
    except ValueError:
        return ""


def _long_date(text: str) -> str:
    """'Sunday, December 20th, 2026' -> '2026-12-20T00:00:00'."""
    match = re.search(r"([A-Z][a-z]+) (\d{1,2})(?:st|nd|rd|th)?, (\d{4})", text)
    try:
        return datetime.strptime(" ".join(match.groups()), "%B %d %Y").isoformat() if match else ""
    except ValueError:
        return ""


def read_song(card: Node | None) -> dict:
    song = {"id": "", "title": "", "artist": "", "year": "", "start": "", "links": []}
    if card is None:
        return song
    for line in card.all("span.d-block"):
        icon = icon_of(line)
        for name, key in (("fa-music", "title"), ("fa-user", "artist"), ("fa-clock", "year"), ("fa-stopwatch", "start")):
            if name in icon.split():
                song[key] = re.sub(r"^Starts at\s*", "", line.text())
    for link in card.all("a"):
        address, _external = web_link(link.get("href"))
        song["id"] = song["id"] or id_in(r"/browse/song/(\d+)", address)
        if address and urllib.parse.urlsplit(address).netloc not in HOSTS | {"flipnot.es"}:
            song["links"].append({"url": address, "text": link.text()})
    return song


def read_watch(doc: Node, flipnote: str) -> dict:
    metas = {}
    for meta in doc.all("meta"):
        metas.setdefault(meta.get("property") or meta.get("name"), meta.get("content"))
    heading = doc.one("h1.entry-title")
    details = doc.one(".watch-details-card") or doc
    if heading is None and not metas.get("og:video"):
        raise Missing(f"Flipnote {flipnote} is not public.")
    stats = {}
    for item in doc.all("#flipnote-stats li"):
        cells = [node for node in item.nodes if isinstance(node, Node)]
        if len(cells) >= 2:
            stats[cells[0].text()] = cells[1].text()
    author = details.one(".profile-right a[href^=/user/]") or details.one("a[href^=/user/]")
    channel, icon = doc.one("#watchChannelLink"), doc.one("#watchChannelImg")
    player = doc.one("sudo-player")
    description = doc.one(".flipnote-description")
    original = doc.one(".watch-original-card .card-body")
    song_card = next((card for card in doc.all("#left-sidebar .card")
                      if card.one(".card-title") and card.one(".card-title").text() == "Song"), None)
    badges = []
    for badge in doc.all(".flipnote-badges .flipnote-badge"):
        link = badge.parent.get("href") if badge.parent is not None and badge.parent.tag == "a" else ""
        badges.append({"text": badge.text(), "icon": icon_of(badge), "url": link,
                       "class": " ".join(re.findall(r"badge-[\w-]+", badge.get("class")))})
    info = {
        "id": flipnote, "title": heading.text() if heading else re.sub(r" - Sudomemo$", "", metas.get("og:title", "")),
        "author": author.text() if author else "", "fsid": fsid_in(author.get("href")) if author else "", "description": description.inner().strip() if description else "",
        "uploaded": _upload_time(details.text()), "channel": id_in(r"/channel/(\d+)", channel.get("href")) if channel else "",
        "channel_name": channel.text() if channel else "", "channel_icon": icon.get("src") if icon else "",
        "region": stats.get("Region", ""), "short_id": stats.get("Flipnote ID", ""),
        "plays": number(stats.get("Plays")), "downloads": number(stats.get("Downloads")),
        "comment_count": number(stats.get("Comments")) or 0,
        "frames": number(player.get("frames")) if player else None, "speed": number(player.get("speed")) if player else None,
        "loops": int("loop" in player.attrs) if player else None,
        "memo_plus": int(bool(player and player.get("mplus"))), "badges": badges, "song": read_song(song_card),
        "mp4_url": absolute(metas["og:video"]) if metas.get("og:video") else "",
        "thumb_url": absolute(metas["og:image"]) if metas.get("og:image") else "",
        "genealogy": doc.one("a[href$=/genealogy]") is not None, "original": {},
    }
    if original is not None:
        links = [link.get("href") for link in original.all("a")]
        info["original"] = {"html": original.inner().strip(), "id": next(filter(None, map(watch_id, links)), ""),
                            "fsid": next(filter(None, map(fsid_in, links)), "")}
    return info


def read_family(doc: Node) -> list[dict]:
    """Every Flipnote in a genealogy (spin-off) tree."""
    holder = doc.one("#genealogy-data")
    try:
        nodes = json.loads(holder.text()) if holder else {}
    except ValueError:
        nodes = {}
    family = []
    for entry in nodes.values() if isinstance(nodes, dict) else []:
        flipnote, parent = str(entry.get("filename") or "").upper(), str(entry.get("parent_filename") or "").upper()
        if not FLIPNOTE.fullmatch(flipnote):
            continue
        family.append({"id": flipnote, "parent": parent if FLIPNOTE.fullmatch(parent) and parent != flipnote else "",
                       "fsid": fsid_in(entry.get("fsid")), "name": str(entry.get("username") or ""),
                       "title": str(entry.get("title") or ""), "uploaded": _family_time(entry),
                       "plays": number(entry.get("view_count")), "missing": int(bool(entry.get("is_missing") or entry.get("gone")))})
    return family


def _family_time(entry: dict) -> str:
    text = f"{entry.get('upload_date') or ''} {entry.get('upload_time') or ''}"
    try:
        return datetime.strptime(re.sub(r"(\d)(st|nd|rd|th)", r"\1", text), "%B %d, %Y %I:%M %p").isoformat()
    except ValueError:
        return ""


def read_categories(doc: Node) -> dict[int, str]:
    found = {}
    for link in doc.all(".hero-grid a[href^=/categories/]"):
        category = id_in(r"/categories/(\d+)", link.get("href"))
        if category:
            found[int(category)] = link.get("title") or link.text()
    return found


def read_category(doc: Node, category: int) -> list[dict]:
    channels = []
    for card in doc.all(".channels-grid .channel-card"):
        link, icon = card.one("h3 a[href^=/channel/]"), card.one("img.channel-icon")
        stats = [number(stat.text()) for stat in card.all(".stat")]
        text = card.one(".description")
        if link is not None:
            channels.append({"id": id_in(r"/channel/(\d+)", link.get("href")), "name": link.text(), "category": category,
                             "icon": icon.get("src") if icon else "", "description": text.text() if text else "",
                             "uploads": stats[0] if stats else None, "plays": stats[1] if len(stats) > 1 else None})
    return [channel for channel in channels if channel["id"]]


def read_found_channels(doc: Node) -> list[dict]:
    """The channels on a page of search results."""
    channels = []
    for result in doc.all(".search-result--channel"):
        link, icon = result.one(".search-channel__name a[href^=/channel/]"), result.one("img.search-channel__icon")
        text = result.one(".search-channel__desc")
        channel = id_in(r"/channel/(\d+)", link.get("href")) if link else ""
        if channel:
            channels.append({"id": channel, "name": link.text(), "icon": icon.get("src") if icon else "", "description": text.text() if text else ""})
    return channels


def read_news_list(doc: Node) -> list[dict]:
    """The articles on one page of the news."""
    articles = []
    for item in doc.all("#sudomemo-news-list li.news"):
        link, banner, date, text = item.one("h2 a"), item.one("img"), item.one(".article-date"), item.one("span i")
        article = news_id(link.get("href")) if link else ""
        if article:
            articles.append({"id": article, "title": link.text(), "banner": absolute(banner.get("src")) if banner and banner.get("src") else "",
                             "published": _long_date(date.text()) if date else "", "summary": text.text() if text else ""})
    return articles


def read_article(doc: Node, article: str) -> dict:
    """A news article: its own markup is kept, and only made safe when it is shown."""
    text, title, moment = doc.one("article.news-article-content"), doc.one(".news-article-header h1"), doc.one(".news-article-meta time")
    if text is None:
        raise Missing(f"The news article {article} is not public.")
    kind, when = doc.one(".news-article-meta strong"), parse_time(moment.get("datetime")) if moment else None
    return {"id": article, "title": title.text() if title else article, "kind": kind.text() if kind else "", "body": text.inner().strip(),
            **({"published": when.astimezone(timezone.utc).replace(tzinfo=None).isoformat(timespec="seconds")} if when else {})}


def notes_in_article(body: Node) -> list[dict]:
    """The Flipnotes shown in a news article: [{id, fsid, title}]."""
    found = {}
    for node in body.walk():
        if node.tag == "iframe":
            flipnote = id_in(r"/watch/embed/([0-9A-Za-z_]+)", node.get("src")).upper()
            if FLIPNOTE.fullmatch(flipnote):
                found.setdefault(flipnote, {"id": flipnote, "fsid": "", "title": ""})["title"] = node.get("title")
        elif node.tag == "sudo-star":
            flipnote = node.get("id").upper()
            if FLIPNOTE.fullmatch(flipnote) and FSID.fullmatch(node.get("fsid").upper()):
                found.setdefault(flipnote, {"id": flipnote, "fsid": "", "title": ""})["fsid"] = node.get("fsid").upper()
    return list(found.values())


def pictures_in_article(body: Node) -> list[str]:
    """Addresses of the pictures in a news article, except the ones this library keeps elsewhere (channel icons, Flipnotes)."""
    return list(dict.fromkeys(absolute(node.get("src")) for node in body.walk() if node.tag == "img" and node.get("src")
                              and not any("rich-channel-card" in up.get("class") for up in ancestors(node))))


def channels_in_article(body: Node) -> list[dict]:
    """The channels a news article has a card for."""
    found = {}
    for link in body.all("a.rich-channel-card"):
        channel, name = id_in(r"/channel/(\d{1,24})", link.get("href")), link.one("strong")
        if channel and name:
            text = link.one(".rich-reference-card__details span")
            found[channel] = {"id": channel, "name": name.text(), "description": text.text() if text else ""}
    return list(found.values())


def ancestors(node: Node):
    while node.parent is not None:
        node = node.parent
        yield node


def read_channel(doc: Node, channel: str) -> dict:
    header = doc.one(".card-title")
    icon = next((image for image in doc.all(".card-body img") if "/dynamic/channel/" in image.get("src")), None)
    if header is None:
        raise Missing(f"Channel {channel} is not public.")
    text = icon.parent.parent.one("span") if icon is not None and icon.parent and icon.parent.parent else None
    table = {}
    for row in doc.all(".channel-info-table tr"):
        cells = row.all("td")
        if len(cells) == 2:
            table[cells[0].text()] = cells[1].text()
    category = next((key for key, name in CATEGORY_NAMES.items() if name == table.get("Category")), None)
    pages = re.search(r"/\s*([\d,]+)", doc.one(".pagination__counter").text()) if doc.one(".pagination__counter") else None
    shown = len(read_tiles(doc.one(".flipnote-grid"))) * (number(pages.group(1)) if pages else 1)
    return {"id": channel, "name": header.text(), "icon": icon.get("src") if icon else "",
            "description": text.text() if text else "", "category": category,
            "flipnotes": number(table.get("Flipnotes")) if number(table.get("Flipnotes")) is not None else shown,
            "permissions": table.get("Permissions", ""), "favorites": number(table.get("Favorite of"))}


def read_playlist(doc: Node, playlist: str) -> dict:
    header = doc.one(".card-title")
    if header is None:
        raise Missing(f"Playlist {playlist} is not public.")
    first = doc.one(".card-body .mb-2 span")
    table = {row.all("td")[0].text(): row.all("td")[1] for row in doc.all("table.info tr") if len(row.all("td")) == 2}
    creator = table["Creator"].one("a") if "Creator" in table else None
    dates = {card.one(".card-header").text(): card.one(".card-body").text() for card in doc.all(".card .card")
             if card.one(".card-header") and card.one(".card-body")}
    return {"id": playlist, "name": header.text(), "description": first.text() if first else "",
            "fsid": fsid_in(creator.get("href")) if creator else "", "owner": creator.text() if creator else "",
            "short_id": table["Playlist ID"].text() if "Playlist ID" in table else "",
            "created": _upload_time(dates.get("Created", "")), "modified": _upload_time(dates.get("Modified", "")),
            "items": read_tiles(doc.one(".flipnote-grid"))}


# ----------------------------------------------------------------- library

_COLORS_SQL = ", ".join(f"{color} INTEGER DEFAULT 0" for color in STAR_COLORS)
_SCHEMA = f"""
CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS creators(
    fsid TEXT PRIMARY KEY, name TEXT, title TEXT, title_tone TEXT, tagline TEXT, plus INTEGER, avatar TEXT,
    rank INTEGER, rank_delta INTEGER, listed INTEGER, views INTEGER, downloads INTEGER, following INTEGER,
    followers INTEGER, stars INTEGER DEFAULT 0, {_COLORS_SQL}, data TEXT, archived_at TEXT, complete INTEGER DEFAULT 0,
    fold TEXT);
CREATE TABLE IF NOT EXISTS creator_history(
    fsid TEXT, archived_at TEXT, name TEXT, rank INTEGER, listed INTEGER, views INTEGER, downloads INTEGER,
    following INTEGER, followers INTEGER, stars INTEGER, {_COLORS_SQL}, PRIMARY KEY(fsid, archived_at));
CREATE TABLE IF NOT EXISTS flipnotes(
    id TEXT PRIMARY KEY, fsid TEXT, author TEXT, title TEXT, description TEXT, uploaded TEXT, channel TEXT, region TEXT,
    short_id TEXT, frames INTEGER, speed INTEGER, memo_plus INTEGER DEFAULT 0, spinoff INTEGER DEFAULT 0, badges TEXT,
    original TEXT, song TEXT, song_start TEXT, plays INTEGER, downloads INTEGER, comments INTEGER,
    stars INTEGER DEFAULT 0, {_COLORS_SQL}, hot REAL DEFAULT 0, mp4 INTEGER DEFAULT 0, ppm INTEGER DEFAULT 0,
    thumb INTEGER DEFAULT 0, gone TEXT, archived_at TEXT, fold TEXT,
    comment_page INTEGER DEFAULT 0, star_page INTEGER DEFAULT 0, comments_top INTEGER, comments_at TEXT, loops INTEGER,
    bare INTEGER DEFAULT 0);
CREATE INDEX IF NOT EXISTS flipnotes_fsid ON flipnotes(fsid);
CREATE INDEX IF NOT EXISTS flipnotes_channel ON flipnotes(channel);
CREATE TABLE IF NOT EXISTS flipnote_history(
    id TEXT, archived_at TEXT, plays INTEGER, downloads INTEGER, comments INTEGER, stars INTEGER, {_COLORS_SQL},
    PRIMARY KEY(id, archived_at));
CREATE TABLE IF NOT EXISTS comments(
    id INTEGER PRIMARY KEY, flipnote TEXT, fsid TEXT, name TEXT, title TEXT, title_tone TEXT, avatar TEXT, at TEXT,
    text TEXT, drawn INTEGER DEFAULT 0, drawn_alt TEXT, reply_to TEXT, pinned INTEGER DEFAULT 0, stars INTEGER DEFAULT 0,
    archived_at TEXT, fold TEXT);
CREATE INDEX IF NOT EXISTS comments_flipnote ON comments(flipnote);
CREATE INDEX IF NOT EXISTS comments_fsid ON comments(fsid);
CREATE TABLE IF NOT EXISTS givers(
    target TEXT, color TEXT, fsid TEXT, count INTEGER, PRIMARY KEY(target, color, fsid));
CREATE TABLE IF NOT EXISTS people(fsid TEXT PRIMARY KEY, name TEXT, avatar TEXT, seen_at TEXT, fold TEXT);
CREATE TABLE IF NOT EXISTS channels(
    id TEXT PRIMARY KEY, name TEXT, description TEXT, category INTEGER, position INTEGER, uploads INTEGER, plays INTEGER,
    flipnotes INTEGER, permissions TEXT, favorites INTEGER, archived_at TEXT, fold TEXT,
    read_order TEXT, read_page INTEGER, read_at TEXT);
CREATE TABLE IF NOT EXISTS playlists(
    id TEXT PRIMARY KEY, fsid TEXT, name TEXT, description TEXT, short_id TEXT, created TEXT, modified TEXT, items TEXT,
    archived_at TEXT, fold TEXT);
CREATE TABLE IF NOT EXISTS songs(id TEXT PRIMARY KEY, title TEXT, artist TEXT, year TEXT, links TEXT, fold TEXT,
    artist_fold TEXT);
CREATE TABLE IF NOT EXISTS family(
    id TEXT PRIMARY KEY, parent TEXT, fsid TEXT, name TEXT, title TEXT, uploaded TEXT, plays INTEGER, missing INTEGER,
    seen_at TEXT);
CREATE INDEX IF NOT EXISTS family_parent ON family(parent);
CREATE TABLE IF NOT EXISTS news(
    id TEXT PRIMARY KEY, title TEXT, summary TEXT, kind TEXT, published TEXT, banner TEXT, body TEXT, notes TEXT,
    archived_at TEXT, fold TEXT);
CREATE TABLE IF NOT EXISTS collections(
    id TEXT PRIMARY KEY, name TEXT, note TEXT, made_at TEXT, changed_at TEXT, gone INTEGER DEFAULT 0, fold TEXT);
CREATE TABLE IF NOT EXISTS collected(
    collection TEXT, kind TEXT, target TEXT, added_at TEXT, PRIMARY KEY(collection, kind, target));
CREATE INDEX IF NOT EXISTS collected_target ON collected(target, kind);
CREATE TABLE IF NOT EXISTS removed(fsid TEXT PRIMARY KEY, at TEXT);
CREATE TABLE IF NOT EXISTS unavailable(id TEXT PRIMARY KEY, at TEXT);
CREATE TABLE IF NOT EXISTS queue(
    id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT, target TEXT, mode TEXT, state TEXT, message TEXT,
    done INTEGER DEFAULT 0, total INTEGER DEFAULT 0, run_at TEXT, updated_at TEXT, turn INTEGER DEFAULT 0, data TEXT,
    place INTEGER DEFAULT 0, parked INTEGER DEFAULT 0, wants TEXT);
"""
# How far things were read:
#   flipnotes.comment_page, star_page   the page of a long comment list, and of its list by stars, to go on with;
#                                       0 = all read, below 0 = the rest is not wanted (now)
#   flipnotes.bare                      1 = saved without its comments, because they were not chosen
#   flipnotes.comments_top              every comment up to this number is here (their numbers only go up)
#   flipnotes.comments_at               when its comments were last read from the first to the last in one go
#   news.archived_at                    when the article was read; NULL = only its line in the list was
#   collections, collected              the groups someone made, and the creators and Flipnotes in them;
#                                       gone = 1: deleted here, so that merging an older copy does not bring it back
#   queue.place                         the order someone gave the jobs; those with the same place take turns
#   queue.parked                        1 = paused on its own; "Continue" leaves it alone
#   channels.read_order, read_page      the page of a channel to go on with; 0 = all read, NULL = never asked for
_ADDED = {  # columns that libraries of older versions do not have
    "flipnotes": {"comment_page": "INTEGER DEFAULT 0", "star_page": "INTEGER DEFAULT 0", "comments_top": "INTEGER",
                  "comments_at": "TEXT", "loops": "INTEGER", "bare": "INTEGER DEFAULT 0"},
    "channels": {"read_order": "TEXT", "read_page": "INTEGER", "read_at": "TEXT"},
    "queue": {"turn": "INTEGER DEFAULT 0", "data": "TEXT", "place": "INTEGER DEFAULT 0", "parked": "INTEGER DEFAULT 0", "wants": "TEXT"},
}
NETWORK = ("creator", "playlist", "channel", "flipnote", "lists", "comments", "news", "section", "family")  # the jobs that read from Sudomemo
WANTS = ("flipnotes", "comments", "lists", "tree")  # what can be chosen for a whole job; "lists": playlists and shelves, "tree": genealogies
USUAL = "flipnotes,comments,lists"
ANSWER_TIME = 600  # seconds the question about long comment lists stays open at least; without an answer they are read
BIG_LIST = 200  # so many comments still to read, and it is asked first whether they are wanted
LAST = 1_000_000  # the turn of a job that only runs when nothing else waits
GROUP_LENGTH, GROUP_NOTE = 80, 1000  # letters in the name of a group, and in its description
PICTURE_TYPES = {".png", ".gif", ".jpg", ".jpeg", ".webp"}
_FILE_TYPES = {"mp4": "mp4", "ppm": "ppm", "thumb": "png", "avatar": "png", "portrait": "png"}


def upsert(db: sqlite3.Connection, table: str, keys: tuple, row: dict, newer: str = "") -> None:
    """Insert a row or update the one with the same key; with ``newer``, only when that column is not older."""
    columns = list(row)
    updates = ", ".join(f"{column}=excluded.{column}" for column in columns if column not in keys)
    guard = f" WHERE COALESCE(excluded.{newer}, '') >= COALESCE({table}.{newer}, '')" if newer else ""
    db.execute(f"INSERT INTO {table}({', '.join(columns)}) VALUES({', '.join('?' * len(columns))}) "
               f"ON CONFLICT({', '.join(keys)}) DO " + (f"UPDATE SET {updates}{guard}" if updates else "NOTHING"),
               list(row.values()))


def color_counts(stars: dict | None) -> dict:
    return {color: int((stars or {}).get(color) or 0) for color in STAR_COLORS}


class Library:
    """A folder with library.sqlite3 and the files that go with it."""

    def __init__(self, folder: Path):
        self.folder = Path(folder).expanduser().resolve()
        self.files = self.folder / "files"
        self.path = self.folder / DB_NAME
        self.guard = threading.RLock()
        self.files.mkdir(parents=True, exist_ok=True)
        with self.writing() as db:
            version = db.execute("PRAGMA user_version").fetchone()[0]
            if version > SCHEMA_VERSION:
                raise Problem(f"{self.folder} was made with a newer version of Offline Sudomemo. Open it with the "
                              "start file inside that folder.")
            db.execute("PRAGMA journal_mode=WAL")
            db.executescript(_SCHEMA)
            self._add_columns(db)
            db.execute(f"PRAGMA user_version={SCHEMA_VERSION}")
            db.execute("INSERT OR IGNORE INTO meta(key, value) VALUES('library_id', ?)", (secrets.token_hex(8),))
            db.executemany("INSERT OR IGNORE INTO meta(key, value) VALUES(?, ?)",
                           [("created_at", now()), ("categories", json.dumps(CATEGORY_NAMES))])

    @staticmethod
    def _add_columns(db: sqlite3.Connection) -> None:
        db.execute("BEGIN IMMEDIATE")  # all of them or none
        for table, columns in _ADDED.items():
            there = {row["name"] for row in db.execute(f"PRAGMA table_info({table})")}
            for name, kind in columns.items():
                if name not in there:
                    db.execute(f"ALTER TABLE {table} ADD COLUMN {name} {kind}")
                    if name == "comments_at":  # older versions saved a Flipnote only once all its comments were read
                        db.execute("UPDATE flipnotes SET comments_at=archived_at, comments_top="
                                   "(SELECT MAX(id) FROM comments WHERE flipnote=flipnotes.id) WHERE archived_at IS NOT NULL")

    def _connect(self) -> sqlite3.Connection:
        db = sqlite3.connect(self.path, timeout=30)
        db.row_factory = sqlite3.Row
        return db

    @contextmanager
    def reading(self):
        db = self._connect()
        try:
            yield db
        finally:
            db.close()

    def _connect_to_write(self) -> sqlite3.Connection:
        """Windows sometimes does not let the database or its -wal file be opened for writing for a moment. SQLite then
        opens it for reading only, says so at the first change, and that connection can never write: a new one can."""
        for wait in (0.05, 0.1, 0.2, 0.4, 0.8, 1.5, 3, 0):
            db = self._connect()
            try:
                version = db.execute("PRAGMA user_version").fetchone()[0]
                db.execute("BEGIN IMMEDIATE")  # goes well on a database that is open for reading only; a change does not
                db.execute(f"PRAGMA user_version={version}")
                db.rollback()
                return db
            except sqlite3.OperationalError as error:
                db.close()
                if not wait or not re.search("readonly|unable to open", str(error)):
                    raise
            time.sleep(wait)
        raise AssertionError

    @contextmanager
    def writing(self):
        with self.guard:
            db = self._connect_to_write()
            try:
                yield db
                db.commit()
            except BaseException:
                db.rollback()
                raise
            finally:
                db.close()

    def meta(self, key: str, default: str = "") -> str:
        with self.reading() as db:
            row = db.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
        return row[0] if row and row[0] is not None else default

    def set_meta(self, **values) -> None:
        with self.writing() as db:
            for key, value in values.items():
                upsert(db, "meta", ("key",), {"key": key, "value": str(value)})

    # files -------------------------------------------------------------

    def file(self, kind: str, fsid: str, name: str) -> Path:
        return self.files / kind / fsid / f"{name}.{_FILE_TYPES[kind]}"

    def comment_file(self, comment: int) -> Path:
        return self.files / "comment" / f"{int(comment) // 10000}" / f"{int(comment)}.png"

    def channel_file(self, channel: str) -> Path:
        return self.files / "channel" / f"{channel}.png"

    def site_file(self, url: str) -> Path:
        return self.files / site_path(url)

    def news_file(self, url: str) -> Path:
        """A picture from the news. Not with Sudomemo's own files, because those also go into empty copies."""
        path = self.files / "news" / site_path(url)[5:]
        if len(path.name) > 60:  # long made-up names that may differ only at their end
            ending = os.path.splitext(urllib.parse.urlsplit(url).path)[1].lower()
            path = path.with_name(hashlib.sha256(absolute(url).encode()).hexdigest()[:24] + ending)
        return path if path.suffix in PICTURE_TYPES else path.with_name(path.name + ".png")

    def href(self, path: Path) -> str:
        """The local address of a saved file ('' when it is not there)."""
        return "/files/" + urllib.parse.quote(path.relative_to(self.files).as_posix()) if path.is_file() else ""

    # saving ------------------------------------------------------------

    def save_creator(self, info: dict, run_at: str) -> None:
        colors = color_counts(info["stars"])
        numbers = {key: info.get(key) for key in ("rank", "listed", "views", "downloads", "following", "followers")}
        total = sum(colors.values())
        with self.writing() as db:
            names = [row[0] for row in db.execute("SELECT DISTINCT author FROM flipnotes WHERE fsid=?", (info["fsid"],))]
            upsert(db, "creators", ("fsid",), {
                "fsid": info["fsid"], "name": info["name"], "title": info["title"], "title_tone": info["title_tone"],
                "tagline": info["tagline"], "plus": info["plus"], "avatar": info["avatar"]["key"], **numbers,
                "rank_delta": info.get("rank_delta"), "stars": total, **colors,
                "data": json.dumps(info["data"], ensure_ascii=False), "archived_at": run_at, "complete": 0,
                "fold": fold(" ".join([info["name"], info["fsid"], *filter(None, names)]))})
            upsert(db, "creator_history", ("fsid", "archived_at"),
                   {"fsid": info["fsid"], "archived_at": run_at, "name": info["name"], **numbers, "stars": total, **colors})
            db.execute("DELETE FROM removed WHERE fsid=?", (info["fsid"],))
            self.save_people(db, [{"fsid": info["fsid"], "name": info["name"], "avatar": info["avatar"]["key"]}], run_at)

    @staticmethod
    def save_people(db: sqlite3.Connection, people: list[dict], seen_at: str) -> None:
        for person in people:
            if person.get("fsid") and person.get("name"):
                known = {"avatar": person["avatar"]} if person.get("avatar") else {}
                upsert(db, "people", ("fsid",), {"fsid": person["fsid"], "name": person["name"], **known, "seen_at": seen_at,
                                                 "fold": fold(f"{person['name']} {person['fsid']}")}, newer="seen_at")

    def save_flipnote(self, fsid: str, info: dict, stars: dict | None, comments: list[dict] | None, family: list[dict],
                      archived_at: str, comment_page: int = 0, star_page: int = 0, whole: bool = True) -> None:
        """Store one Flipnote with everything around it, in one go. ``whole``: these are all its comments; None: they
        were not wanted, so what is here of them stays as it is."""
        flipnote = info["id"]
        with self.writing() as db:
            old = db.execute("SELECT * FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
            if stars is not None:
                colors = {color: sum(giver["count"] for giver in stars.get(color, [])) for color in STAR_COLORS}
            else:  # the star lookup failed: keep what an earlier run found
                colors = {color: old[color] if old else 0 for color in STAR_COLORS}
            total = sum(colors.values()) or info.get("tile_stars") or 0
            song, bare = info["song"], 0
            if comments is None:
                whole, amount, known = False, info["comment_count"], old and old["archived_at"]
                bare = int(old["bare"] or 0) if known else int(amount > 0)
                comment_page, star_page = (old["comment_page"] or 0, old["star_page"] or 0) if known else (-bare, -bare)
            else:
                comment_page, star_page, amount = abs(comment_page), abs(star_page), max(info["comment_count"], len(comments))
            upsert(db, "flipnotes", ("id",), {
                "id": flipnote, "fsid": fsid, "author": info["author"], "title": info["title"],
                "description": info["description"], "uploaded": info["uploaded"], "channel": info["channel"],
                "region": info["region"], "short_id": info["short_id"], "frames": info["frames"], "speed": info["speed"], "loops": info.get("loops"),
                "memo_plus": info["memo_plus"], "spinoff": info["spinoff"],
                "badges": json.dumps(info["badges"], ensure_ascii=False),
                "original": json.dumps(info["original"], ensure_ascii=False), "song": song["id"],
                "song_start": song["start"], "plays": info["plays"], "downloads": info["downloads"],
                "comments": amount, "stars": total, **colors,
                "hot": hot_score(total, info["uploaded"], archived_at),
                "mp4": int(self.file("mp4", fsid, flipnote).is_file()), "ppm": int(self.file("ppm", fsid, flipnote).is_file()),
                "thumb": int(self.file("thumb", fsid, flipnote).is_file()), "gone": None, "archived_at": archived_at,
                "comment_page": comment_page, "star_page": star_page, "bare": bare, **({"comments_at": archived_at} if whole else {}),
                "fold": fold(f"{info['title']} {plain_text(info['description'])} {info['short_id']} {flipnote}")})
            upsert(db, "flipnote_history", ("id", "archived_at"),
                   {"id": flipnote, "archived_at": archived_at, "plays": info["plays"], "downloads": info["downloads"],
                    "comments": amount, "stars": total, **colors})
            if stars is not None:
                self._save_givers(db, flipnote, stars, archived_at)
            if comments is not None:
                self._save_comments(db, flipnote, comments, archived_at)
                if not comment_page:
                    self._no_gaps(db, flipnote)
                self._settle(db, flipnote, next((mark for mark in (old["comment_page"], old["star_page"]) if mark), 0) if old and not old["bare"] else 0)
            db.execute("DELETE FROM unavailable WHERE id=?", (flipnote,))
            if song["id"]:
                upsert(db, "songs", ("id",), {"id": song["id"], "title": song["title"], "artist": song["artist"],
                                              "year": song["year"], "links": json.dumps(song["links"], ensure_ascii=False),
                                              "fold": fold(song["title"]), "artist_fold": fold(song["artist"])})
            for member in family:
                upsert(db, "family", ("id",), {**member, "seen_at": archived_at}, newer="seen_at")

    def _save_comments(self, db: sqlite3.Connection, flipnote: str, comments: list[dict], archived_at: str) -> None:
        for comment in comments:
            self.save_people(db, [{**comment, "avatar": comment["avatar"]["key"]}], archived_at)
            given = comment.get("stars")
            row = {"id": comment["id"], "flipnote": flipnote, "fsid": comment["fsid"], "name": comment["name"],
                   "title": comment["title"], "title_tone": comment["title_tone"], "avatar": comment["avatar"]["key"],
                   "at": comment["at"], "text": comment["text"], "drawn": int(bool(comment["drawn_url"])),
                   "drawn_alt": comment["drawn_alt"], "reply_to": comment["reply_to"], "pinned": comment["pinned"],
                   "archived_at": archived_at,
                   "fold": fold(f"{plain_text(comment['text'])} {comment['drawn_alt']} {comment['name']}")}
            if given is not None:
                row["stars"] = sum(giver["count"] for givers in given.values() for giver in givers)
                self._save_givers(db, f"c{comment['id']}", given, archived_at)
            upsert(db, "comments", ("id",), row)

    @staticmethod
    def _no_gaps(db: sqlite3.Connection, flipnote: str) -> None:
        """All comments of this Flipnote are here now."""
        db.execute("UPDATE flipnotes SET comments_top=(SELECT MAX(id) FROM comments WHERE flipnote=flipnotes.id), "
                   "comments_at=COALESCE(comments_at, (SELECT MIN(archived_at) FROM comments WHERE flipnote=flipnotes.id)) WHERE id=?", (flipnote,))

    def comment_ids(self, flipnote: str) -> set[int]:
        with self.reading() as db:
            return {row[0] for row in db.execute("SELECT id FROM comments WHERE flipnote=?", (flipnote,))}

    def add_comments(self, flipnote: str, comments: list[dict], **marks) -> bool:
        """One more page of a long comment list, together with where to go on after it. False when the user does not
        want the rest any more."""
        with self.writing() as db:
            self._save_comments(db, flipnote, comments, now())
            unwanted = db.execute("SELECT 1 FROM flipnotes WHERE id=? AND (comment_page<0 OR star_page<0)", (flipnote,)).fetchone()
            if unwanted:
                marks = {key: -value for key, value in marks.items()}
            db.execute(f"UPDATE flipnotes SET {', '.join(f'{key}=?' for key in marks)} WHERE id=?", [*marks.values(), flipnote])
            if marks.get("comment_page") == 0:
                self._no_gaps(db, flipnote)
        return not unwanted

    def long_lists(self) -> list[dict]:
        """Flipnotes with comments that are still to be read, the shortest list first."""
        with self.reading() as db:
            return [dict(row) for row in db.execute(
                "SELECT id, fsid, title, comments, comment_page, star_page, comments_top, (SELECT COUNT(*) FROM comments c WHERE c.flipnote=flipnotes.id) AS saved "
                "FROM flipnotes WHERE comment_page>0 OR star_page>0 ORDER BY comments, id")]

    def want_long_lists(self, wanted: bool, flipnote: str = "") -> None:
        """Whether the rest of the long comment lists is to be read: of one Flipnote, or of all that are waiting for it."""
        with self.writing() as db:
            self._want(db, wanted, flipnote)
            self._ask_about(db)

    @staticmethod
    def _want(db: sqlite3.Connection, wanted: bool, flipnote: str = "") -> None:
        for column in ("comment_page", "star_page"):
            db.execute(f"UPDATE flipnotes SET {column}=-{column} WHERE {column}{'<' if wanted else '>'}0"
                       + (" AND id=?" if flipnote else ""), (flipnote,) if flipnote else ())
        if flipnote:  # someone decided about it, or its job did
            db.execute("UPDATE flipnotes SET bare=0 WHERE id=?", (flipnote,))

    def catch_up(self, pack: set[str]) -> None:
        """Comments are wanted now for these Flipnotes: those that were saved without get theirs with the long lists."""
        with self.writing() as db:
            for (flipnote,) in db.execute("SELECT id FROM flipnotes WHERE bare=1").fetchall():
                if flipnote in pack:
                    self._want(db, True, flipnote)
                    self._settle(db, flipnote, 0)

    def unanswered(self, patience: float = 0) -> bool:
        """Nobody said whether the big comment lists are wanted: then they are read, after everything else. With
        ``patience``, only when the question was there for so many seconds. True when there is something to read now."""
        asked = self.jobs("kind='comments' AND state='asking'")
        if not asked or (parse_time(now()) - parse_time(asked[0]["updated_at"])).total_seconds() < patience:
            return False
        lists = loads(asked[0]["data"], [])
        if not self.answer_comments(lists, set(lists)):
            return False
        self.follow("comments", "")
        log(f"No answer about {len(lists)} long comment lists: they are on the list now.")
        return True

    def _settle(self, db: sqlite3.Connection, flipnote: str, before: int) -> None:
        """Is the rest of this comment list read? Of a short one yes, of a big one only when the user says so. What
        was decided earlier (``before``: its mark until now) stays."""
        row = db.execute("SELECT comments, comment_page, star_page, (SELECT COUNT(*) FROM comments c WHERE c.flipnote=f.id) AS saved, "
                         "(SELECT COUNT(*) FROM comments c WHERE c.flipnote=f.id AND c.stars>0) AS starred FROM flipnotes f WHERE id=?", (flipnote,)).fetchone()
        left = (max(0, row["comments"] - row["saved"]) if row["comment_page"] else 0) + (max(0, row["starred"] - 20) if row["star_page"] else 0)
        if before < 0 or (not before and left > BIG_LIST):
            self._want(db, False, flipnote)
            if not before:
                self._ask_about(db, [flipnote])

    @staticmethod
    def _ask_about(db: sqlite3.Connection, more=(), less=()) -> None:
        """Keep the question about big comment lists up to date: one job that waits for an answer, with the Flipnotes it is about."""
        row = db.execute("SELECT id, data FROM queue WHERE kind='comments' AND target='big' AND state='asking'").fetchone()
        if not row and not more:
            return
        unread = {item[0] for item in db.execute("SELECT id FROM flipnotes WHERE comment_page<0 OR star_page<0")}
        asked = [flipnote for flipnote in dict.fromkeys([*loads(row["data"] if row else "", []), *more]) if flipnote in unread and flipnote not in less]
        if not asked:
            db.execute("DELETE FROM queue WHERE kind='comments' AND target='big'")
        elif row:  # its time stays as it was, or the pages would refresh themselves for every list
            db.execute("UPDATE queue SET data=? WHERE id=?", (json.dumps(asked), row["id"]))
        else:
            db.execute("INSERT INTO queue(kind, target, mode, state, message, run_at, updated_at, turn, data) "
                       "VALUES('comments', 'big', '', 'asking', '', ?, ?, ?, ?)", (now(), now(), LAST, json.dumps(asked)))

    def answer_comments(self, shown: list[str], wanted: set[str]) -> int:
        """The answer about the big comment lists that were ``shown``. Returns how many of them are read now."""
        with self.writing() as db:
            row = db.execute("SELECT data FROM queue WHERE kind='comments' AND target='big' AND state='asking'").fetchone()
            asked = set(loads(row["data"], [])) if row else set()
            chosen = [flipnote for flipnote in shown if flipnote in wanted and flipnote in asked]
            for flipnote in chosen:
                self._want(db, True, flipnote)
            self._ask_about(db, less=set(shown))
        return len(chosen)

    def pause_comments(self, flipnote: str) -> None:
        """Leave the rest of one comment list for later."""
        self.want_long_lists(False, flipnote)
        if not self.long_lists():
            with self.writing() as db:
                db.execute("DELETE FROM queue WHERE kind='comments' AND target='' AND state IN ('waiting', 'paused')")

    def resume_comments(self, flipnote: str) -> None:
        """Go on with one comment list; someone who asks for that does not want to wait until everything else is done."""
        self.want_long_lists(True, flipnote)
        self.enqueue("comments", "")
        with self.writing() as db:
            db.execute("UPDATE queue SET turn=0 WHERE kind='comments' AND target='' AND state='waiting' AND turn>=?", (LAST,))

    def _save_givers(self, db: sqlite3.Connection, target: str, stars: dict, seen_at: str) -> None:
        db.execute("DELETE FROM givers WHERE target=?", (target,))
        for color, givers in stars.items():
            for giver in givers:
                if color in STAR_COLORS and giver["fsid"]:
                    db.execute("INSERT OR REPLACE INTO givers(target, color, fsid, count) VALUES(?, ?, ?, ?)",
                               (target, color, giver["fsid"], giver["count"]))
        self.save_people(db, [{**giver, "avatar": giver["avatar"]["key"]} for givers in stars.values() for giver in givers],
                         seen_at)

    def remember(self, people: list[dict]) -> None:
        """Names and pictures of people who are not in the library themselves."""
        with self.writing() as db:
            self.save_people(db, people, now())

    def new_channel(self, channel: dict) -> None:
        """A channel that is only mentioned somewhere; what is known already stays."""
        with self.writing() as db:
            insert_new(db, "channels", {**{key: channel[key] for key in ("id", "name", "description")}, "category": channel.get("category"),
                                        "fold": fold(f"{channel['name']} {channel['description']}")})
            if channel.get("category"):
                db.execute("UPDATE channels SET category=? WHERE id=? AND category IS NULL", (channel["category"], channel["id"]))

    def in_channel(self, channel: str) -> int:
        with self.reading() as db:
            return db.execute("SELECT COUNT(*) FROM flipnotes WHERE channel=?", (channel,)).fetchone()[0]

    def save_channel(self, channel: dict, archived_at: str) -> None:
        row = {key: value for key, value in channel.items() if key != "icon" and value is not None}
        with self.writing() as db:
            upsert(db, "channels", ("id",), {**row, "archived_at": archived_at,
                                             "fold": fold(f"{channel['name']} {channel.get('description') or ''}")})

    def save_playlist(self, playlist: dict, archived_at: str) -> None:
        with self.writing() as db:
            upsert(db, "playlists", ("id",), {
                **{key: playlist[key] for key in ("id", "fsid", "name", "description", "short_id", "created", "modified")},
                "items": json.dumps(playlist["items"], ensure_ascii=False), "archived_at": archived_at,
                "fold": fold(f"{playlist['name']} {playlist['description']}")})

    def saved(self) -> set[str]:
        """Every Flipnote that is here with its page and video."""
        with self.reading() as db:
            return {row[0] for row in db.execute("SELECT id FROM flipnotes WHERE archived_at IS NOT NULL AND mp4=1")}

    def unwanted(self) -> tuple[set[str], set[str]]:
        """(creators the user removed, Flipnotes that were not public when they were tried)."""
        with self.reading() as db:
            return ({row[0] for row in db.execute("SELECT fsid FROM removed")}, {row[0] for row in db.execute("SELECT id FROM unavailable")})

    def unsaved(self, fsid: str = "", playlist: str = "") -> list[dict]:
        """Flipnotes that are only known from a list: from one playlist, from the playlists and shelves of one creator,
        or from all of them."""
        return self._missing(self._listed(fsid, playlist))

    def _listed(self, fsid: str = "", playlist: str = "") -> dict[str, dict]:
        with self.reading() as db:
            owners = db.execute("SELECT data FROM creators WHERE ?='' OR fsid=?", (fsid, fsid)).fetchall() if not playlist else []
            data = [loads(row[0], {}) for row in owners]
            shelves = [shelf for part in data for shelf in part.get("shelves") or []]
            listed = {str(entry.get("id")) for part in data for entry in part.get("playlists") or []}
            listed |= {str(entry.get("id")) for shelf in shelves for entry in shelf.get("playlists") or []} | {playlist}
            tiles = {str(tile.get("id")): tile for shelf in shelves for tile in shelf.get("tiles") or []}
            for row in db.execute("SELECT id, fsid, items FROM playlists"):
                if row["id"] in listed or (not playlist and fsid in ("", row["fsid"])):
                    for tile in loads(row["items"], []):
                        tiles.setdefault(str(tile.get("id")), tile)
        return tiles

    def pack(self, kind: str, target: str) -> set[str]:
        """The Flipnotes a job is about, as far as they are known: a creator's own, those of a channel, a playlist ..."""
        if kind == "family":
            return set(self.relatives(*target.partition(":")[::2]))
        if kind in ("lists", "playlist"):
            return set(self._listed(target) if kind == "lists" else self._listed(playlist=target))
        with self.reading() as db:
            if kind == "news":
                rows = db.execute("SELECT notes FROM news WHERE ?1 IN ('', id)", (target,)).fetchall()
                return {str(note.get("id")) for (notes,) in rows for note in loads(notes, [])}
            where = {"creator": "fsid=?", "channel": "channel=?", "flipnote": "id=?",
                     "section": "channel IN (SELECT id FROM channels WHERE category=CAST(? AS INTEGER))"}.get(kind)
            return {row[0] for row in db.execute(f"SELECT id FROM flipnotes WHERE {where}", (target,))} if where else set()

    def relatives(self, kind: str, target: str) -> dict[str, dict]:
        """Every Flipnote in the genealogies of those of a job: what they were made from, and all spin-offs."""
        todo = list(self.pack(kind, target))
        with self.reading() as db:
            members = {row["id"]: row for row in db.execute("SELECT id, parent, fsid, name, title, missing FROM family")}
        children: dict[str, list[str]] = {}
        for row in members.values():
            if row["parent"]:
                children.setdefault(row["parent"], []).append(row["id"])
        found: dict[str, dict] = {}
        while todo:
            flipnote = todo.pop()
            row = members.get(flipnote)
            if flipnote in found or row is None:
                continue
            found[flipnote] = {"id": flipnote, "fsid": row["fsid"], "title": row["title"] or "", "name": row["name"] or "", "stars": 0,
                               "spinoff": int(bool(row["parent"])), "missing": row["missing"]}
            todo += [row["parent"], *children.get(flipnote, ())]
        return found

    def unsaved_family(self, kind: str, target: str) -> list[dict]:
        """Those of them that can be saved and are not here yet."""
        return self._missing({key: tile for key, tile in self.relatives(kind, target).items() if not tile["missing"]})

    def _missing(self, tiles: dict[str, dict]) -> list[dict]:
        """Those of these Flipnotes that can be saved and are not here yet."""
        saved, (removed, unavailable) = self.saved(), self.unwanted()
        return [tile for key, tile in tiles.items() if FLIPNOTE.fullmatch(key) and FSID.fullmatch(str(tile.get("fsid") or ""))
                and key not in saved and key not in unavailable and tile["fsid"] not in removed]

    def unsaved_news(self, article: str = "") -> list[dict]:
        """Flipnotes shown in the news (or in one article) that are not here yet, the newest article first."""
        with self.reading() as db:
            rows = db.execute("SELECT notes FROM news WHERE archived_at IS NOT NULL AND ?1 IN ('', id) ORDER BY published DESC", (article,)).fetchall()
        tiles = {str(note.get("id")): {"name": "", "stars": 0, "spinoff": 0, **note} for (notes,) in rows for note in loads(notes, [])}
        return self._missing(tiles)

    def save_news(self, article: dict, archived_at: str | None = None) -> None:
        """What a list says about an article, or, with ``archived_at``, the article itself."""
        with self.writing() as db:
            old = db.execute("SELECT * FROM news WHERE id=?", (article["id"],)).fetchone()
            if old and old["archived_at"] and not archived_at:
                article = {key: value for key, value in article.items() if key != "published"}  # the article knows the exact time
            row = {**(dict(old) if old else {}), **article, **({"archived_at": archived_at} if archived_at else {})}
            row["fold"] = news_fold(row)
            upsert(db, "news", ("id",), row)

    def not_public(self, flipnote: str) -> None:
        with self.writing() as db:
            db.execute("INSERT OR REPLACE INTO unavailable VALUES(?, ?)", (flipnote, now()))

    def set_channel(self, channel: str, **values) -> None:
        with self.writing() as db:
            db.execute(f"UPDATE channels SET {', '.join(f'{key}=?' for key in values)} WHERE id=?", [*values.values(), channel])

    def finish_creator(self, fsid: str, run_at: str, listed: set[str] | None, complete: bool = True) -> None:
        """Mark a run as complete; Flipnotes that vanished from the site are kept and marked."""
        with self.writing() as db:
            if listed is not None:
                for (flipnote,) in db.execute("SELECT id FROM flipnotes WHERE fsid=? AND gone IS NULL", (fsid,)).fetchall():
                    if flipnote not in listed:
                        db.execute("UPDATE flipnotes SET gone=? WHERE id=?", (run_at, flipnote))
            names = [row[0] for row in db.execute("SELECT DISTINCT author FROM flipnotes WHERE fsid=?", (fsid,))]
            name = db.execute("SELECT name FROM creators WHERE fsid=?", (fsid,)).fetchone()[0]
            db.execute("UPDATE creators SET complete=?, fold=? WHERE fsid=?",
                       (int(complete), fold(" ".join([name or "", fsid, *filter(None, names)])), fsid))

    def _remove_flipnotes(self, db: sqlite3.Connection, ids: list[str]) -> list[Path]:
        """Take Flipnotes out of the lists; returns the files that can go once that is saved."""
        files = []
        for flipnote in ids:
            row = db.execute("SELECT fsid FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
            for (comment, has_drawing) in db.execute("SELECT id, drawn FROM comments WHERE flipnote=?", (flipnote,)).fetchall():
                db.execute("DELETE FROM givers WHERE target=?", (f"c{comment}",))
                if has_drawing:
                    files.append(self.comment_file(comment))
            db.execute("DELETE FROM givers WHERE target=?", (flipnote,))
            db.execute("DELETE FROM comments WHERE flipnote=?", (flipnote,))
            db.execute("DELETE FROM flipnote_history WHERE id=?", (flipnote,))
            db.execute("DELETE FROM flipnotes WHERE id=?", (flipnote,))
            db.execute("DELETE FROM collected WHERE kind='flipnote' AND target=?", (flipnote,))
            files += [self.file(kind, row["fsid"], flipnote) for kind in ("mp4", "ppm", "thumb") if row]
        self._ask_about(db)
        return files

    def remove_creator(self, fsid: str) -> None:
        """Take a creator's own things out of the library (comments they left elsewhere stay)."""
        with self.writing() as db:
            files = self._remove_flipnotes(db, [row[0] for row in db.execute("SELECT id FROM flipnotes WHERE fsid=?", (fsid,))])
            for table in ("creators", "creator_history", "playlists"):
                db.execute(f"DELETE FROM {table} WHERE fsid=?", (fsid,))
            db.execute("DELETE FROM queue WHERE target=? AND state!='running'", (fsid,))
            db.execute("DELETE FROM collected WHERE kind='creator' AND target=?", (fsid,))
            upsert(db, "removed", ("fsid",), {"fsid": fsid, "at": now()})
        for path in files:
            remove_quietly(path)
        for kind in ("mp4", "ppm", "thumb", "portrait"):
            shutil.rmtree(self.files / kind / fsid, ignore_errors=True)

    def only_from_channel(self, channel: str) -> list[str]:
        """The Flipnotes of a channel that are here only because of it: their creator is not in the library, and
        no playlist, shelf or news article has them."""
        with self.reading() as db:
            ids = {row[0] for row in db.execute("SELECT id FROM flipnotes WHERE channel=? AND fsid NOT IN (SELECT fsid FROM creators)", (channel,))}
            for (items,) in db.execute("SELECT items FROM playlists"):
                ids -= {str(tile.get("id")) for tile in loads(items, [])}
            for (notes,) in db.execute("SELECT notes FROM news"):
                ids -= {str(note.get("id")) for note in loads(notes, [])}
            for (data,) in db.execute("SELECT data FROM creators"):
                ids -= {str(tile.get("id")) for shelf in loads(data, {}).get("shelves") or [] for tile in shelf.get("tiles") or []}
        return sorted(ids)

    def remove_channel(self, channel: str) -> int:
        """Take the Flipnotes out that are here only because this channel was archived."""
        ids = self.only_from_channel(channel)
        with self.writing() as db:
            files = self._remove_flipnotes(db, ids)
            db.execute("UPDATE channels SET read_order=NULL, read_page=NULL, read_at=NULL WHERE id=?", (channel,))
            db.execute("DELETE FROM queue WHERE kind='channel' AND target=? AND state!='running'", (channel,))
        for path in files:
            remove_quietly(path)
        return len(ids)

    # groups ------------------------------------------------------------

    @staticmethod
    def group_named(db: sqlite3.Connection, name: str, but: str = "") -> str:
        """The number of the group with this name, however it is written."""
        row = db.execute("SELECT id FROM collections WHERE fold=? AND gone=0 AND id!=?", (fold(name), but)).fetchone()
        return row[0] if row else ""

    def _group(self, db: sqlite3.Connection, group: str) -> str:
        row = db.execute("SELECT name FROM collections WHERE id=? AND gone=0", (group,)).fetchone()
        if not row:
            raise Problem("This group does not exist any more.")
        return row[0]

    def make_group(self, name: str, note: str = "") -> str:
        name, stamp = group_name(name), now()
        with self.writing() as db:
            if self.group_named(db, name):
                raise Problem(f"There is already a group called {name}.")
            group = secrets.token_hex(8)
            db.execute("INSERT INTO collections VALUES(?, ?, ?, ?, ?, 0, ?)", (group, name, note.strip()[:GROUP_NOTE], stamp, stamp, fold(name)))
        return group

    def change_group(self, group: str, name: str, note: str) -> None:
        name = group_name(name)
        with self.writing() as db:
            self._group(db, group)
            if self.group_named(db, name, group):
                raise Problem(f"There is already a group called {name}.")
            db.execute("UPDATE collections SET name=?, note=?, changed_at=?, fold=? WHERE id=?", (name, note.strip()[:GROUP_NOTE], now(), fold(name), group))

    def delete_group(self, group: str) -> str:
        """Only the group goes; the creators and Flipnotes in it stay."""
        with self.writing() as db:
            name = self._group(db, group)
            db.execute("UPDATE collections SET gone=1, name='', note='', fold='', changed_at=? WHERE id=?", (now(), group))
            db.execute("DELETE FROM collected WHERE collection=?", (group,))
        return name

    def into_group(self, group: str, things: list[tuple[str, str]]) -> tuple[str, int]:
        """(the group's name, how many of these creators and Flipnotes were not in it yet)"""
        with self.writing() as db:
            name = self._group(db, group)
            before, stamp = db.total_changes, now()
            db.executemany("INSERT OR IGNORE INTO collected VALUES(?, ?, ?, ?)", [(group, kind, target, stamp) for kind, target in things])
            return name, db.total_changes - before

    def out_of_group(self, group: str, things: list[tuple[str, str]]) -> tuple[str, int]:
        with self.writing() as db:
            name = self._group(db, group)
            before = db.total_changes
            db.executemany("DELETE FROM collected WHERE collection=? AND kind=? AND target=?", [(group, kind, target) for kind, target in things])
            return name, db.total_changes - before

    def set_groups(self, kind: str, target: str, wanted: set[str], shown: set[str]) -> None:
        """Put one creator or Flipnote into the wanted groups, and take it out of the others that were shown."""
        with self.writing() as db:
            there = {row[0] for row in db.execute("SELECT id FROM collections WHERE gone=0")}
            db.executemany("INSERT OR IGNORE INTO collected VALUES(?, ?, ?, ?)", [(group, kind, target, now()) for group in sorted(wanted & there)])
            db.executemany("DELETE FROM collected WHERE collection=? AND kind=? AND target=?", [(group, kind, target) for group in sorted(shown - wanted)])

    # queue -------------------------------------------------------------

    def usual(self) -> str:
        """What is saved when nobody says otherwise: what was chosen the last time something was added."""
        return self.meta("wants") or USUAL

    def enqueue(self, kind: str, target: str, mode: str = "", turn: int = 0, wants: str | None = None) -> int:
        """Add a job, or return the one that is already waiting for the same thing. ``wants``: some of WANTS, with commas."""
        usual = self.usual()
        with self.writing() as db:
            row = db.execute("SELECT id, state, wants FROM queue WHERE kind=? AND target=? AND state IN ('waiting', 'paused', 'asking')", (kind, target)).fetchone()
            if not row:
                row = db.execute("SELECT id, state, wants FROM queue WHERE kind=? AND target=? AND state='running' AND ? IN ('', mode)", (kind, target, mode)).fetchone()
                if row and wants is not None and not set(wants.split(",")) <= set((row["wants"] or USUAL).split(",")):
                    row = None  # what is being done now does less than this
            if row:
                if wants is not None and row["state"] != "running":  # one that was going to do less now does what is asked for as well
                    db.execute("UPDATE queue SET wants=? WHERE id=?", (",".join(dict.fromkeys([*(row["wants"] or USUAL).split(","), *wants.split(",")])), row["id"]))
                if row["state"] in ("waiting", "paused") or mode:
                    db.execute("UPDATE queue SET state='waiting', message='', parked=0, mode=COALESCE(NULLIF(?, ''), mode) WHERE id=? AND state!='running'", (mode, row["id"]))
                return int(row["id"])
            stamp = now()
            cursor = db.execute("INSERT INTO queue(kind, target, mode, state, message, run_at, updated_at, turn, wants, place) "
                                "VALUES(?, ?, ?, 'waiting', '', ?, ?, ?, ?, (SELECT COALESCE(MAX(place), 0) FROM queue WHERE state IN ('running', 'waiting', 'paused')))",
                                (kind, target, mode, stamp, stamp, turn, usual if wants is None else wants))
            db.execute("DELETE FROM queue WHERE state IN ('done', 'failed') AND id NOT IN "
                       "(SELECT id FROM queue WHERE state IN ('done', 'failed') ORDER BY id DESC LIMIT 20)")
            return int(cursor.lastrowid)

    def follow(self, kind: str, target: str, turn: int = LAST, wants: str | None = None) -> None:
        """Add a job that comes by itself, unless the same one was paused: then it stays so."""
        if not self.jobs("kind=? AND target=? AND state='paused'", kind, target):
            self.enqueue(kind, target, turn=turn, wants=wants)

    def move_job(self, job: int, step: str, beside: int = 0) -> None:
        """Put a job "first", one "up" or "down", or "before" or "after" another one. From then on they are done in that order."""
        with self.writing() as db:
            row = db.execute("SELECT kind FROM queue WHERE id=? AND state IN ('running', 'waiting', 'paused')", (job,)).fetchone()
            if not row:
                return  # it ended meanwhile
            these = f"state IN ('running', 'waiting', 'paused') AND kind {'IN' if row['kind'] in NETWORK else 'NOT IN'} ({', '.join('?' * len(NETWORK))})"
            line = [item[0] for item in db.execute(f"SELECT id FROM queue WHERE {these} ORDER BY state='running' DESC, place, turn, id", NETWORK)]
            old = line.index(job)
            if step == "first":  # the others go on taking turns
                if old:
                    db.execute(f"UPDATE queue SET place=(SELECT MIN(place) FROM queue WHERE {these})-1 WHERE id=?", (*NETWORK, job))
                return
            line.remove(job)
            if step in ("before", "after"):
                if beside not in line:
                    return
                new = line.index(beside) + (step == "after")
            else:
                new = max(0, old + {"up": -1, "down": 1}[step])
            line.insert(new, job)
            db.executemany("UPDATE queue SET place=? WHERE id=?", [(place, item) for place, item in enumerate(line, 1)])

    def cancel(self) -> list[dict]:
        """Forget every job that is not done, also the running ones, and what would follow by itself. Returns those jobs."""
        with self.writing() as db:
            jobs = [dict(row) for row in db.execute("SELECT * FROM queue WHERE state NOT IN ('done', 'failed')")]
            db.execute("DELETE FROM queue WHERE state NOT IN ('done', 'failed')")
        self.want_long_lists(False)
        self.set_meta(cancelled_at=now())
        return jobs

    def set_job(self, job: int, **values) -> None:
        values["updated_at"] = now()
        with self.writing() as db:
            db.execute(f"UPDATE queue SET {', '.join(f'{key}=?' for key in values)} WHERE id=?", [*values.values(), job])

    def jobs(self, where: str, *inputs) -> list[dict]:
        with self.reading() as db:
            return [dict(row) for row in db.execute(f"SELECT * FROM queue WHERE {where} ORDER BY place, turn, id", inputs)]

    def next_job(self, kinds: tuple = (), but: bool = False) -> dict | None:
        """The next waiting job of these ``kinds`` (or, with ``but``, of all others). They go by their place;
        with the same one, a job that had many turns lets the others go first."""
        these = f"kind {'NOT IN' if but or not kinds else 'IN'} ({', '.join('?' * len(kinds))})"
        with self.writing() as db:
            # Whoever asks is done with the last one, even if that could not be noted because the disk was full.
            db.execute(f"UPDATE queue SET state='waiting' WHERE state='running' AND {these}", kinds)
            db.execute("UPDATE queue SET state='paused' WHERE state='waiting' AND parked=1")
            row = db.execute(f"SELECT * FROM queue WHERE state='waiting' AND {these} ORDER BY place, turn, id LIMIT 1", kinds).fetchone()
            if row:
                db.execute("UPDATE queue SET state='running', updated_at=? WHERE id=?", (now(), row["id"]))
        return dict(row) if row else None


def plain_text(fragment: str) -> str:
    return parse_html(fragment or "").text()


def group_name(name: str) -> str:
    """A group's name as it is kept: one line, not too long."""
    name = " ".join(name.split())[:GROUP_LENGTH].strip()
    if not fold(name).strip():
        raise Problem("Please give the group a name.")
    return name


def news_fold(row: dict) -> str:
    """What the search looks through for a news article."""
    return fold(f"{row.get('title') or ''} {row.get('summary') or ''} {plain_text(row.get('body') or '')}")


def remove_quietly(path: Path) -> None:
    try:
        path.unlink()
    except OSError:
        pass  # already gone, or a virus scanner has it open for a moment


def site_path(url: str) -> str:
    """Where one of Sudomemo's own files (style, font, icon) is kept, relative to files/."""
    parts = urllib.parse.urlsplit(absolute(url))
    pieces = [re.sub(r"[^0-9A-Za-z._@+-]", "_", piece).strip(". ")[:110] or "_"
              for piece in urllib.parse.unquote(parts.path).split("/") if piece not in ("", ".", "..")]
    host = "" if parts.netloc in HOSTS else "ext/" + re.sub(r"[^0-9A-Za-z.-]", "_", parts.netloc) + "/"
    stem, extension = os.path.splitext("/".join(pieces) or "index")
    query = [(key, value) for key, value in urllib.parse.parse_qsl(parts.query, keep_blank_values=True) if key != "ver"]
    if query:
        stem += "__" + hashlib.sha256(urllib.parse.urlencode(query).encode()).hexdigest()[:8]
    return f"site/{host}{stem}{extension.lower() or '.bin'}"


def replace_file(partial: Path, destination: Path) -> None:
    """Move a finished file into place; on Windows a scanner may hold it for a moment."""
    for attempt in range(8):
        try:
            os.replace(partial, destination)
            return
        except PermissionError:
            if attempt == 7:
                raise
            time.sleep(0.25 * (attempt + 1))


def write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    data = text.encode("utf-8")
    if path.is_file() and path.read_bytes() == data:
        return
    partial = path.with_name(f"{path.name}.{os.getpid()}.part")
    partial.write_bytes(data)
    replace_file(partial, path)


# ----------------------------------------------------------- reading Sudomemo

PLAYER, CERTIFICATES = "flipnote.webcomponent.min.js", "certifi-2026.11.20-py3-none-any.whl"
PARTS = {  # what the program downloads for itself: one exact version of each, checked before it is used
    PLAYER: ("https://cdn.jsdelivr.net/npm/flipnote.js@6.3.1/dist/flipnote.webcomponent.min.js",
             "46b437117e53c2292bf86f3e9e605c9fd27ddb00810c8b60df7d6d04015b8a0c", "flipnote.js, the player for original Flipnotes"),
    CERTIFICATES: ("https://files.pythonhosted.org/packages/6d/39/5eec3296860b94ac20bb8ed807725b88f6adfab3f343df592afd975f5f86/"
                   "certifi-2026.11.20-py3-none-any.whl",
                   "7422df25243767b9877031a2248cb14d09ddac9beee846f4cef3d5c9191d488f", "the list of trusted website certificates"),
}


def part_file(library: Library, name: str) -> Path | None:
    """One of the PARTS, when it is here and exactly what it should be."""
    path = library.folder / "program" / name
    try:
        return path if hashlib.sha256(path.read_bytes()).hexdigest() == PARTS[name][1] else None
    except OSError:
        return None


_fetching = threading.Lock()


def fetch_parts(library: Library) -> bool:
    """Download the PARTS that are missing. Browsing works without them, so a failure is only mentioned."""
    complete = True
    with _fetching:
        for name, (url, sha256, what) in PARTS.items():
            if part_file(library, name):
                continue
            say(f"[>] Downloading {what}")
            data = download_part(url, sha256)
            if data:
                path = library.folder / "program" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                partial = path.with_name(f"{name}.{os.getpid()}.part")
                partial.write_bytes(data)
                replace_file(partial, path)
            else:
                complete = False
                say("[!] That did not work. It is tried again the next time.")
    return complete


def download_part(url: str, sha256: str) -> bytes:
    """A file whose exact contents are known in advance; b"" when it cannot be had."""
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    # A new computer may not know the certificate of the server yet. The checksum alone decides whether the file
    # is the right one, so it may come over a connection that could not be verified.
    for context in (ssl.create_default_context(), ssl._create_unverified_context()):
        try:
            with urllib.request.urlopen(request, timeout=30, context=context) as response:
                data = response.read(8 * 1024 * 1024)
            return data if hashlib.sha256(data).hexdigest() == sha256 else b""
        except (OSError, http.client.HTTPException) as exc:
            if not isinstance(getattr(exc, "reason", exc), ssl.SSLCertVerificationError):
                return b""
    return b""


def trusted(certificates: Path | None) -> ssl.SSLContext:
    """What to check websites against: this computer's certificates (virus scanners add theirs there) and the current list."""
    context = ssl.create_default_context()
    if certificates:
        with zipfile.ZipFile(certificates) as package:
            text = package.read("certifi/cacert.pem").decode("utf-8")
        found = re.findall(r"-----BEGIN CERTIFICATE-----[0-9A-Za-z+/=\s]+-----END CERTIFICATE-----", text)
        context.load_verify_locations(cadata="\n".join(found))
    context.verify_flags &= ~getattr(ssl, "VERIFY_X509_STRICT", 0)  # those of virus scanners rarely pass this extra check
    return context


class Brake:
    """Makes everything that is waiting stop at once, with the reason."""

    def __init__(self):
        self.event, self.reason = threading.Event(), ""

    def pull(self, reason: str) -> None:
        if not self.event.is_set():
            self.reason = reason
            self.event.set()

    def insist(self, reason: str) -> None:
        """The same, when someone pressed a button: that counts more than whatever stopped it before."""
        self.reason = reason
        self.event.set()

    def release(self) -> None:
        """Ready for the next job, once everything of the last one has stopped."""
        self.event.clear()

    def rest(self, seconds: float) -> None:
        if self.event.wait(max(0.0, seconds)):
            raise Paused(self.reason)


class Pace:
    """Keeps requests of one kind a minimum time apart, whichever thread makes them; after a quiet time, ``burst`` of them
    may come at once. After a refusal they come slower, and later only as much faster again as went well before."""

    def __init__(self, gap: float, brake: Brake, burst: int = 1):
        self.normal = self.gap = self.floor = gap
        self.steady = 300  # so many requests have to work before it gets faster than what went well
        self.brake, self.burst, self.next, self.fine, self.pauses, self.guard = brake, burst, 0.0, 0, 0, threading.Lock()
        self.since, self.good = 1000, None  # how many worked since the last break, and the last one that did

    def wait(self) -> None:
        while True:
            self.brake.rest(0)  # when everything stops, nobody takes a turn any more
            with self.guard:
                moment, pauses, gap = time.monotonic(), self.pauses, self.gap
                self.next = max(moment, self.next) + gap
                moment = max(moment, self.next - self.burst * gap)
            try:
                self.brake.rest(moment - time.monotonic())
            except Paused:
                with self.guard:  # the turn was not used, so the next job need not wait for it
                    if pauses == self.pauses:
                        self.next -= gap
                raise
            if pauses == self.pauses:  # otherwise a pause began while this one was waiting for its turn
                return

    def worked(self) -> None:
        """After a good while without complaints, go back towards the normal pace."""
        with self.guard:
            self.fine += 1
            if self.gap > self.floor and self.fine % 40 == 0:
                self.gap = max(self.floor, self.gap * 0.8)
            elif self.floor > self.normal and self.fine % self.steady == 0:  # the site may be less busy by now
                self.gap = self.floor = max(self.normal, self.floor * 0.9)

    def slower(self) -> None:
        """This was too fast: go on at two thirds of it, and stay clearly below it afterwards."""
        with self.guard:
            self.floor = min(self.normal * 6, self.gap * 1.2)
            self.gap, self.fine = min(self.normal * 10, self.gap * 1.5), 0
            self.steady = min(self.steady * 2, 10_000)  # and take longer each time to try it again

    def pause(self, seconds: float) -> None:
        """Everyone waits, also those who already had a turn coming, and then they come one by one."""
        with self.guard:
            self.next = max(self.next, time.monotonic() + seconds + (self.burst - 1) * self.gap)
            self.pauses += 1


class Robots:
    """Sudomemo's robots.txt, as it applies to this program."""

    def __init__(self, text: str):
        groups, agents, in_rules = {}, [], False
        for line in text.splitlines():
            field, colon, value = line.split("#", 1)[0].partition(":")
            field, value = field.strip().lower(), value.strip()
            if not colon:
                continue
            if field == "user-agent":
                if in_rules:
                    agents, in_rules = [], False
                agents.append(value.lower())
                groups.setdefault(value.lower(), [])
            elif agents:
                in_rules = True
                for agent in agents:
                    groups[agent].append((field, value))
        own = next((rules for agent, rules in groups.items() if agent != "*" and AGENT.lower().startswith(agent)), None)
        rules = own if own is not None else groups.get("*", [])
        self.rules = [(field == "allow", value, re.compile(re.escape(value).replace(r"\*", ".*").replace(r"\$", "$")))
                      for field, value in rules if field in ("allow", "disallow") and value]
        delays = [float(value) for field, value in rules if field == "crawl-delay" and re.fullmatch(r"\d+(\.\d+)?", value)]
        self.delay = max(delays, default=0.0)

    def allows(self, path: str) -> bool:
        matching = [(len(value), allow) for allow, value, pattern in self.rules if pattern.match(path)]
        return max(matching)[1] if matching else True  # the longest rule wins; Allow wins a tie


class Tries:
    """The failures of one request. It is given up only if Sudomemo answers another one and this still does not work."""

    def __init__(self, client: "Client", pace: Pace, request: tuple, patient: bool = False):
        self.client, self.pace, self.request, self.patient, self.failed, self.last = client, pace, request, patient, 0, False

    def enough(self) -> bool:
        """It failed once more: is that enough?"""
        self.failed += 1
        return self.last

    def compare(self) -> None:
        """Only this one, or everything of its kind? The last one that worked tells: it is asked for again until it
        arrives, however long that takes. (Without one, an ordinary page has to do.)"""
        if self.failed >= self.client.TRIES and not self.patient:
            url, form, referer = self.pace.good if self.pace.good not in (None, self.request) else (ORIGIN + "/search/", None, "")
            try:
                self.client.fetch(url, form=form, referer=referer, patient=True)
            except Paused:
                raise
            except Problem:
                pass  # that is an answer too
            self.last = True


class Client:
    """HTTPS with connections kept open, one honest name, a steady pace, and a brake. There is one for as long as the
    program runs, so that what it learned about the right pace is not forgotten between two jobs, and so that Sudomemo
    sees one visitor instead of a new one with every request."""

    # Seconds to wait after a refusal: the next one each time a break did not help, about a day altogether. The first
    # is for a single refusal, which happens now and then; the next request usually works again.
    BREAKS = (5, 30, 60, 120, 300, 600, 1200, 1800) + (3600,) * 22
    AWAY = (3, 10, 30, 60, 120, 300) + (600,) * 140  # seconds to wait while there is no connection: also about a day
    AGAIN = 5  # seconds before one page or file that gave an error is asked again: this, then twice as much ...
    TRIES = 3  # after so many failures of one request, another one is tried to compare

    def __init__(self, brake: Brake, certificates: Path | None = None):
        self.context, self.certificates = trusted(certificates), certificates
        self.brake = brake
        self.site = Pace(SITE_GAP, brake)  # everything except files together, and each kind on its own:
        self.notes, self.pages = Pace(NOTE_GAP, brake, NOTE_BURST), Pace(PAGE_GAP, brake)
        self.lookups, self.media = Pace(SITE_GAP, brake), Pace(FILE_GAP, brake)
        self.level = self.helped = self.away = 0
        self.slowed: set[Pace] = set()  # the kinds that came slower after the last breaks, until enough of them worked
        self.rest_start = self.rest_end = float("-inf")
        self.rest_note, self.rest_guard = (0.0, ""), threading.Lock()
        self.local = threading.local()
        self.cookies: dict[str, str] = {}
        self.robots: Robots | None = None
        self.robots_at, self.robots_guard = 0.0, threading.Lock()

    def _exchange(self, method: str, url: str, headers: dict, data: bytes | None):
        """One request on this thread's open connection to that server (reopened if it was closed)."""
        parts = urllib.parse.urlsplit(url)
        connections = self.local.__dict__.setdefault("connections", {})
        target = parts.path + (f"?{parts.query}" if parts.query else "")
        if parts.netloc in HOSTS and self.cookies:
            headers = {**headers, "Cookie": "; ".join(f"{name}={value}" for name, value in list(self.cookies.items()))}
        for fresh in (False, True):
            connection = connections.get(parts.netloc)
            if connection is None:
                connection = connections[parts.netloc] = http.client.HTTPSConnection(parts.netloc, timeout=45, context=self.context)
                fresh = True
            try:
                connection.request(method, urllib.parse.quote(target, safe="/?&=%+,;:@!$'()*~#"), body=data,
                                   headers={"User-Agent": USER_AGENT, "Accept-Encoding": "gzip", **headers})
                response = connection.getresponse()
                if parts.netloc in HOSTS:
                    self._keep_cookies(response.headers.get_all("Set-Cookie") or [])
                return response
            except (OSError, http.client.HTTPException):
                connection.close()
                connections.pop(parts.netloc, None)
                if fresh:
                    raise
        raise http.client.HTTPException("no connection")

    def _keep_cookies(self, lines: list[str]) -> None:
        """The visit that Sudomemo gives everyone who comes along. It is forgotten when the program is closed."""
        for line in lines:
            name, equals, value = line.split(";", 1)[0].strip().partition("=")
            if not equals or not name or len(value) > 4000:
                continue
            if not value or value == "deleted" or re.search(r";\s*(?:max-age=(?:0|-\d+)\b|expires=[^;]*\b19[67]\d\b)", line, re.I):
                self.cookies.pop(name, None)
            else:
                self.cookies[name] = value

    def _drop(self, url: str) -> None:
        connection = self.local.__dict__.setdefault("connections", {}).pop(urllib.parse.urlsplit(url).netloc, None)
        if connection:
            connection.close()

    def _allowed(self, url: str) -> str:
        parts = urllib.parse.urlsplit(url)
        if parts.scheme != "https" or parts.netloc not in HOSTS | CDN_HOSTS:
            raise Missing(f"{url} is not on Sudomemo.")
        if parts.netloc in HOSTS:
            with self.robots_guard:
                if self.robots is None or time.monotonic() - self.robots_at > 24 * 3600:
                    self.robots, self.robots_at = self._read_robots(), time.monotonic()
                    if self.robots.delay > self.site.normal:
                        self.site.normal = self.site.floor = self.site.gap = self.robots.delay
            if not self.robots.allows(parts.path + (f"?{parts.query}" if parts.query else "")):
                raise Missing(f"Sudomemo's robots.txt asks programs not to read {parts.path}.")
        return url

    def _read_robots(self) -> Robots:
        while True:
            self.site.wait()
            sent = time.monotonic()
            try:
                response = self._exchange("GET", ORIGIN + "/robots.txt", {"Accept": "text/plain"}, None)
                body = response.read()
            except (OSError, http.client.HTTPException) as exc:
                self._drop(ORIGIN)
                self._lost(type(exc).__name__, sent)
                continue
            if response.status == 200:
                self._worked(self.pages)
                return Robots((gzip.decompress(body) if body[:2] == b"\x1f\x8b" else body).decode("utf-8", "replace"))
            if response.status in (404, 410):
                return Robots("")
            if self._challenge(response, body):
                self._stop(self.CHECK)
            if response.status == 429:
                self._refused(self.pages, pause_asked(response), sent, "/robots.txt")
            elif response.status >= 500:
                self._lost(f"HTTP {response.status}", sent)
            else:
                self._stop(f"Sudomemo's robots.txt could not be read (HTTP {response.status}), so nothing was requested.")

    def _pace(self, url: str, form: dict | None) -> Pace:
        """Which kind of request this is. Sudomemo counts the pages of Flipnotes, whatever part of the comments they show."""
        if form is not None:
            return self.lookups
        return self.notes if re.fullmatch(r"/watch/[^/]+", urllib.parse.urlsplit(url).path) else self.pages

    def _stop(self, reason: str):
        self.brake.pull(reason)
        raise Paused(reason)

    CHECK = ("Sudomemo is showing its browser check, which this program does not try to get around. "
             "Wait a while, then press Continue.")

    def fetch(self, url: str, pace: Pace | None = None, *, form: dict | None = None, referer: str = "",
              accept: str = "text/html,*/*;q=0.8", patient: bool = False) -> bytes:
        """One page. When Sudomemo asks for a break or cannot be reached, this waits and goes on by itself. Only a page
        that still fails when others work is given up; a ``patient`` request never is."""
        url = self._allowed(url)
        data = urllib.parse.urlencode(form).encode() if form is not None else None
        pace, request = pace or self._pace(url, form), (url, form, referer)
        redirects, tries = 0, Tries(self, pace, request, patient)
        while True:
            pace.wait()
            if pace is not self.media:
                self.site.wait()
            headers = {"Accept": accept, **({"Referer": referer} if referer else {})}
            if data is not None:
                headers.update({"Content-Type": "application/x-www-form-urlencoded", "X-Requested-With": "XMLHttpRequest",
                                "Origin": ORIGIN})
            sent = time.monotonic()
            try:
                response = self._exchange("POST" if data is not None else "GET", url, headers, data)
                body = response.read()
            except (OSError, http.client.HTTPException) as exc:
                self._drop(url)
                if tries.enough():
                    raise Problem(f"{urllib.parse.urlsplit(url).path} did not answer ({type(exc).__name__}).") from exc
                self._lost(type(exc).__name__, sent)
                tries.compare()
                continue
            if body[:2] == b"\x1f\x8b":
                body = gzip.decompress(body)
            if self._challenge(response, body):
                self._stop(self.CHECK)
            status = response.status
            if status == 200:
                self._worked(pace)
                if pace is not self.media:
                    pace.good = request
                    self.site.worked()
                pace.worked()
                return body
            if status in (301, 302, 303, 307, 308):
                target = urllib.parse.urljoin(url, response.getheader("Location") or "")
                redirects += 1
                if "/login" in urllib.parse.urlsplit(target).path or redirects > 5:
                    raise Missing(f"{urllib.parse.urlsplit(url).path} is only shown to signed-in users.")
                url = self._allowed(target)
                continue
            if status in (404, 410):
                raise Missing(f"{urllib.parse.urlsplit(url).path} does not exist on Sudomemo.")
            if status in (401, 403):
                raise Missing(f"{urllib.parse.urlsplit(url).path} is not public (HTTP {status}).")
            asked, enough = pause_asked(response), tries.enough()
            if status == 429 or asked:
                if enough:
                    raise Refused(f"Sudomemo refused {urllib.parse.urlsplit(url).path} {tries.failed} times.")
                self._refused(pace, asked, sent, f"{address_in(url)} (HTTP {status})")
                tries.compare()
            elif status in (502, 503, 504) or status >= 520:  # the server behind it is not there
                if enough:
                    raise Problem(f"HTTP {status} for {url}")
                self._lost(f"HTTP {status}", sent)
                tries.compare()
            elif status >= 500 and tries.failed < 4:  # usually only this page
                self.brake.rest(self.AGAIN * tries.failed)
            else:
                raise Problem(f"HTTP {status} for {url}")

    def _worked(self, pace: Pace) -> None:
        with self.rest_guard:
            pace.since += 1
            self.away = 0
            if pace.since == 10:  # the last break was long enough
                self.slowed.discard(pace)
                self.helped = self.level

    def _refused(self, pace: Pace, asked: int, sent: float, what: str) -> None:
        """Sudomemo refused a request, so everything waits for a while and then goes on by itself. If others of its kind
        worked after the last break, they came too fast, so they get slower; if not, that break was too short."""
        with self.rest_guard:
            if sent <= self.rest_start:
                return  # it was on its way when the last break began
            log(f"Refused: {what}" + (f", {sent - self.rest_end:.0f} s and {pace.since} like it after the last break" if self.rest_start > 0 else "")
                + (f"; it asks to wait {asked} s" if asked else ""))
            if pace.since >= 10:
                self.level = 0 if pace.since >= 600 and not asked else 1
            else:
                self.level += 1
                if self.level == 2:
                    self.level = max(2, self.helped)  # what it took the last time
            for kind in (self.notes, self.pages, self.lookups, self.media):
                kind.since = 0
            if self.level >= len(self.BREAKS):
                self.level = 0
                self._stop("Sudomemo has refused every request for a day. Press Continue to try again.")
            if self.level and pace not in self.slowed:  # once, not again while nothing was tried at the new pace yet
                self.slowed.add(pace)
                pace.slower()
                if pace is not self.notes:  # these are counted on their own; of others that is not known
                    self.site.slower()
            self._rest(max(asked, self.BREAKS[self.level]), "Sudomemo asked for a break")

    def _lost(self, problem: str, sent: float) -> None:
        """No connection, or the server is down: everything waits, then tries again."""
        with self.rest_guard:
            if sent <= self.rest_start:
                return
            if self.away >= len(self.AWAY):
                self.away = 0
                self._stop(f"Sudomemo could not be reached for a long time ({problem}). Press Continue to try again.")
            self.away += 1
            log(f"No answer: {problem}")
            self._rest(self.AWAY[self.away - 1], "Sudomemo cannot be reached")

    def _rest(self, seconds: float, why: str) -> None:
        self.rest_start = time.monotonic()
        self.rest_end, self.rest_note = self.rest_start + seconds, (time.time() + seconds, why)
        self.site.pause(seconds)
        self.notes.pause(seconds)
        (say if seconds >= 30 else log)(f"    [i] {why}; going on by itself {clock(time.time() + seconds)}.")

    def resting(self) -> tuple[float, str] | None:
        """(when it goes on, why) while everything waits for Sudomemo; short pauses are not worth mentioning."""
        until, why = self.rest_note
        return (until, why) if time.monotonic() < self.rest_end and (self.level or self.away > 1) else None

    @staticmethod
    def _challenge(response, body: bytes) -> bool:
        """The site's protection asking for a real browser, or refusing the connection altogether."""
        start = body[:8000]
        return ((response.getheader("cf-mitigated") or "").lower() == "challenge" or b"<title>Just a moment..." in start
                or (response.status in (403, 503) and (b"cf-error-details" in start or b"Attention Required! | Cloudflare" in start)))

    def page(self, path: str, referer: str = "") -> Node:
        return parse_html(self.fetch(absolute(path), referer=referer).decode("utf-8", "replace"))

    def stars(self, form: dict, referer: str) -> dict | None:
        """Who gave stars, by colour: the read-only lookup every visitor's browser makes. None: it did not say."""
        try:
            body = self.fetch(ORIGIN + "/login/endpoint/star", form=form, referer=referer,
                              accept="application/json, */*;q=0.5")
        except (Paused, Refused):
            raise
        except Missing:
            return {}
        except Problem:
            return None
        if not body.strip():
            return {}  # how Sudomemo answers for something without stars
        try:
            answer = json.loads(body.decode("utf-8", "replace"))
        except ValueError:
            return None
        if not isinstance(answer, dict) or answer.get("result") != "success":
            return {}
        result = {}
        colors = (answer.get("info") or {}).get("stars") or {}
        for color, givers in colors.items() if isinstance(colors, dict) else []:
            for giver in givers or []:
                fsid, image, code = fsid_in(giver.get("fsid")), str(giver.get("profile_img") or ""), str(giver.get("pfp_mplus") or "")
                address = f"/thumbframe/{fsid}/{image}.png" + (f"?mplus={code}" if code else "")
                result.setdefault(color, []).append({"fsid": fsid, "name": str(giver.get("screen_name") or ""),
                                                     "count": number(giver.get("count")) or 0, "avatar": picture_ref(address)})
        return result

    def download(self, url: str, destination: Path, referer: str = ORIGIN + "/") -> bool:
        """Save a file. False when the site does not have it; the file only appears once it is complete."""
        try:
            url = self._allowed(url)
        except Missing:
            return False
        destination.parent.mkdir(parents=True, exist_ok=True)
        partial = destination.with_name(f"{destination.name}.{os.getpid()}-{threading.get_ident()}.part")
        redirects, tries = 0, Tries(self, self.media, (url, None, referer))
        while True:
            self.media.wait()
            self.brake.rest(self.rest_end - time.monotonic())  # files wait during a break too
            sent = time.monotonic()
            try:
                response = self._exchange("GET", url, {"Accept": "*/*", "Accept-Encoding": "identity", "Referer": referer}, None)
                if response.status != 200:
                    response.read()
            except (OSError, http.client.HTTPException) as exc:
                problem = type(exc).__name__
            else:
                if response.status in (301, 302, 303, 307, 308) and redirects < 5:
                    redirects += 1
                    try:
                        url = self._allowed(urllib.parse.urljoin(url, response.getheader("Location") or ""))
                    except Missing:
                        return False
                    continue
                if response.status == 429 and not tries.enough():
                    self._refused(self.media, pause_asked(response), sent, f"{address_in(url)} (HTTP 429)")
                    tries.compare()
                    continue
                if response.status >= 500 and not tries.enough():  # usually only this one
                    self.brake.rest(self.AGAIN * tries.failed)
                    tries.compare()
                    continue
                if response.status != 200:
                    return False
                try:
                    problem, start = self._receive(response, partial)
                    if start and not problem:
                        if not right_kind(destination.suffix, start):
                            return False
                        replace_file(partial, destination)
                        self._worked(self.media)
                        self.media.worked()
                        return True
                finally:
                    remove_quietly(partial)
                if not problem:  # an empty file; that is not the connection's fault
                    tries.failed += 1
                    if tries.failed >= 3:
                        return False
                    self.brake.rest(self.AGAIN * tries.failed)
                    continue
            self._drop(url)
            if tries.enough():
                return False
            self._lost(problem, sent)
            tries.compare()

    @staticmethod
    def _receive(response, path: Path) -> tuple[str, bytes]:
        """Write an answer to a file. Returns what went wrong with the connection ("" = nothing) and how the file
        begins; trouble with the disk is raised."""
        size, start, expected = 0, b"", number(response.getheader("Content-Length"))
        with open(path, "wb") as handle:
            while True:
                try:
                    chunk = response.read(256 * 1024)
                except (OSError, http.client.HTTPException) as exc:
                    return type(exc).__name__, start
                if not chunk:
                    break
                start = start or chunk[:64]
                size += len(chunk)
                handle.write(chunk)
        return "" if expected in (None, size) else "IncompleteRead", start


def address_in(url: str) -> str:
    """An address without the site's name, for the log."""
    parts = urllib.parse.urlsplit(url)
    return parts.path + (f"?{parts.query}" if parts.query else "")


def pause_asked(response) -> int:
    """How many seconds a server asks to wait (Retry-After, as a number or a date), a week at most; 0 when it does not say."""
    text = (response.getheader("Retry-After") or "").strip()
    try:
        seconds = float(text) if text.isdigit() else (parsedate_to_datetime(text) - datetime.now(timezone.utc)).total_seconds()
    except (TypeError, ValueError, OverflowError):
        return 0
    return int(min(max(0.0, seconds), 7 * 86400))


def right_kind(suffix: str, start: bytes) -> bool:
    """Does a file begin the way its type should? Catches error pages saved as pictures."""
    suffix = suffix.lower()
    if suffix in (".png", ".jpg", ".jpeg", ".gif", ".webp"):  # Sudomemo sometimes names a GIF .png
        return start[:4] == b"\x89PNG" or start[:3] == b"\xff\xd8\xff" or start[:4] == b"GIF8" or start[:4] == b"RIFF"
    if suffix == ".mp4":
        return start[4:8] == b"ftyp"
    if suffix == ".ppm":
        return start[:4] == b"PARA"
    if suffix in (".woff2", ".woff"):
        return start[:3] == b"wOF"
    return not start.lstrip().lower().startswith((b"<!doctype html", b"<html"))


# --------------------------------------------------------------- collecting

_SITE_IMAGES = ([f"/theatre_assets/images/star/star_{color}.png" for color in STAR_COLORS]
                + [f"/theatre_assets/images/movie-icon/icon-{name}.png" for name in ("stars", "mplus", "spinoff")]
                + [f"/theatre_assets/images/categories/index/category_button_inner_{index}.png" for index in CATEGORY_NAMES]
                + ["/theatre_assets/images/default-icon.gif", "/theatre_assets/images/badge/plus_badge_text_black.png"])


class Archiver:
    """Does one job that reads from Sudomemo's public pages: a creator, a playlist, a part of a channel ..."""

    COMMENT_PAGES, STAR_PAGES = 5, 2  # read together with a Flipnote; the rest of a longer list comes last of all

    def __init__(self, library: Library, net: Client, report, job: dict | None = None):
        self.library, self.net, self.brake, self.report, self.job = library, net, net.brake, report, job or {}
        self.wants = set((self.job.get("wants") or USUAL).split(","))
        self.data = loads(self.job.get("data"), {})  # what this job keeps from one part to the next
        self.files = ThreadPoolExecutor(max_workers=6, thread_name_prefix="file")
        self.guard = threading.Lock()
        self.look_guard = threading.Lock()
        self.saving: dict[Path, object] = {}
        self.channels_seen: set[str] = set()
        self.next_look = 0.0
        self.again = bool(self.job.get("turn"))  # this is not the first try

    def run(self) -> str:
        """Do the job. Returns a summary for the list of jobs."""
        if shutil.disk_usage(self.library.folder).free < 500 * 1024 * 1024:
            raise Paused("This disk is almost full. Make some room, then press Continue")
        kind, target, mode = self.job["kind"], self.job["target"], self.job["mode"] or ""
        if kind == "comments":
            return self.long_lists()
        summary = self.do(kind, target, mode)
        self.brake.rest(0)  # nothing follows when everything was cancelled just now
        if "comments" in self.wants:
            self.library.catch_up(self.library.pack(kind, target))
        if "tree" in self.wants and kind != "family":
            left = len(self.library.unsaved_family(kind, target))
            if left:
                self.library.follow("family", f"{kind}:{target}", 0, self.also())
                summary += f" {plural(left, 'more Flipnote')} from the genealogies {'come' if left > 1 else 'comes'} next" + (", if you want them." if left > PART else ".")
        return summary

    def also(self) -> str:
        """What a job that comes out of this one saves of each Flipnote."""
        return "flipnotes" + (",comments" if "comments" in self.wants else "")

    def do(self, kind: str, target: str, mode: str) -> str:
        if kind == "family":
            return self.family(target, mode)
        if kind == "creator":
            return self.creator(target, mode, self.job["run_at"])
        if kind == "channel":
            return self.channel(target, mode)
        if kind == "playlist":
            return self.playlist(target)
        if kind == "lists":
            return self.lists(target)
        if kind == "news":
            return self.news(target, mode)
        if kind == "section":
            return self.section(int(target), mode)
        return self.single(target)

    def close(self, finished: bool = True) -> None:
        """Wait for the files on their way; those that did not start yet are only fetched when the job went well."""
        self.files.shutdown(wait=True, cancel_futures=not finished)

    def between(self) -> None:
        """Called again and again during a long job: someone who asks for a channel hears at once how big it is."""
        if time.monotonic() >= self.next_look:
            self.next_look = time.monotonic() + 1.5
            for job in self.library.jobs("state='waiting' AND kind='channel' AND COALESCE(mode, '')='' AND id!=?", self.job.get("id")):
                try:
                    details = self.channel_details(self.net.page(f"/channel/{job['target']}"), job["target"])
                    many = details["flipnotes"] > PART
                    self.library.set_job(job["id"], **({"state": "asking"} if many else {"mode": "all"}))
                except Paused:
                    raise
                except Refused:
                    self.next_look = float("inf")  # it is asked again when it is its turn
                    return
                except Exception as exc:
                    self.library.set_job(job["id"], state="failed", message=str(exc))

    def save(self, url: str, path: Path, referer: str = ORIGIN + "/", again: bool = False):
        """Download a file in the background, once; the future is True when the file is there."""
        with self.guard:
            future = self.saving.get(path)
            if future is None:
                future = self.saving[path] = self.files.submit(self._save, url, path, referer, again)
            return future

    def _save(self, url: str, path: Path, referer: str, again: bool) -> bool:
        if path.is_file() and path.stat().st_size and not again:
            return True
        return self.net.download(url, path, referer)

    def picture(self, person: dict) -> None:
        """A profile picture, 192 pixels square."""
        ref = person["avatar"]
        if ref["key"]:
            code = f"&mplus={ref['code']}" if ref.get("code") else ""
            self.save(f"{ref['url']}?size=l&square=1{code}", self.library.file("avatar", ref["fsid"], ref["key"]))

    def site_image(self, url: str) -> None:
        if url and urllib.parse.urlsplit(absolute(url)).netloc in HOSTS:
            self.save(absolute(url), self.library.site_file(url))

    # the site's look ---------------------------------------------------

    def look(self, kind: str, doc: Node) -> None:
        """Keep the styles a kind of page uses, with their fonts and pictures (once per library)."""
        with self.look_guard:
            if self.library.meta(f"look:{kind}"):
                return
            parts = []
            for node in doc.walk():
                if node.tag == "link" and "stylesheet" in node.get("rel").split() and node.get("href"):
                    local = self._stylesheet(absolute(node.get("href")))
                    if local:
                        parts.append({"css": local})
                elif node.tag == "style" and not any(up.tag == "svg" for up in ancestors(node)):
                    parts.append({"style": self._css("".join(text for text in node.nodes if isinstance(text, str)), ORIGIN + "/")})
            body = doc.one("body")
            if parts:
                self.library.set_meta(**{f"look:{kind}": json.dumps({"parts": parts, "body": body.get("class") if body else "",
                                                                    "at": now()}, ensure_ascii=False)})

    def _stylesheet(self, url: str) -> str:
        path = self.library.site_file(url)
        if not path.is_file():
            try:
                text = self.net.fetch(url, self.net.media, accept="text/css,*/*;q=0.1").decode("utf-8", "replace")
            except Paused:
                raise
            except Problem:
                return ""
            write_text(path, self._css(text, url))
        return "/files/" + urllib.parse.quote(path.relative_to(self.library.files).as_posix())

    def _css(self, text: str, base: str) -> str:
        def fonts(match):  # every browser of the last ten years reads .woff2, so only that copy is kept
            sources = re.findall(r"url\([^)]*\)(?:\s*format\([^)]*\))?", match.group(1))
            modern = [source for source in sources if ".woff2" in source]
            return f"src:{', '.join(modern)}" if modern else ("" if sources else match.group(0))

        def address(match):
            reference = match.group(1).strip().strip("\"'")
            if reference.startswith(("data:", "#")) or not reference:
                return match.group(0)
            target = urllib.parse.urljoin(base, reference)
            parts = urllib.parse.urlsplit(target)
            if parts.scheme != "https" or parts.netloc not in HOSTS | CDN_HOSTS:
                return "url(data:,)"
            if parts.path.lower().endswith(".css"):
                return f'url("{self._stylesheet(target)}")'
            path = self.library.site_file(target)
            self.save(target, path, base)
            return f'url("/files/{urllib.parse.quote(path.relative_to(self.library.files).as_posix())}")'

        text = re.sub(r"@font-face\s*\{[^}]*\}", lambda face: re.sub(r"src\s*:\s*([^;}]*)", fonts, face.group(0)), text)
        return re.sub(r"url\(((?:\"[^\"]*\"|'[^']*'|[^)\"'])*)\)", address, text)

    def site_files(self) -> None:
        """What all pages need: Sudomemo's own pictures and styles, and the channel directory."""
        for image in _SITE_IMAGES:
            self.site_image(image)
        if not self.library.meta("look:search"):
            self.look("search", self.net.page("/search/"))
        self.directory()

    # channels ----------------------------------------------------------

    def directory(self) -> None:
        """The channel directory: all categories, their channels, descriptions and icons."""
        last = parse_time(self.library.meta("directory_at"))
        if last and (datetime.now(timezone.utc) - last).days < DIRECTORY_DAYS:
            return
        self.report(message="Reading the channel directory")
        doc = self.net.page("/categories/")
        self.look("categories", doc)
        categories = read_categories(doc) or CATEGORY_NAMES
        for category in categories:
            position, page = 0, 1
            path = f"/categories/{category}"
            while page < 200:
                listing = self.net.page(path + (f"?page={page}" if page > 1 else ""), referer=ORIGIN + "/categories/")
                for channel in read_category(listing, category):
                    position += 1
                    self.library.save_channel({**channel, "position": position}, now())
                    self.save(absolute(channel["icon"]), self.library.channel_file(channel["id"]))
                if not next_page(listing, page):
                    break
                page += 1
        self.library.set_meta(directory_at=now(), categories=json.dumps(categories, ensure_ascii=False))

    def known_channel(self, info: dict) -> None:
        """Make sure a Flipnote's channel is known; old weekly topics are not in the directory."""
        channel = info["channel"]
        if not channel:
            return
        with self.guard:
            if channel in self.channels_seen:
                return
            self.channels_seen.add(channel)
        with self.library.reading() as db:
            known = db.execute("SELECT 1 FROM channels WHERE id=?", (channel,)).fetchone()
        if not known:
            try:
                details = read_channel(self.net.page(f"/channel/{channel}"), channel)
            except Paused:
                raise
            except Problem:
                details = {"id": channel, "name": info["channel_name"], "icon": info["channel_icon"]}
            self.library.save_channel(details, now())
        if info["channel_icon"]:
            self.save(absolute(info["channel_icon"]), self.library.channel_file(channel))

    def channel_details(self, doc: Node, channel: str) -> dict:
        details = read_channel(doc, channel)
        self.library.save_channel(details, now())
        if details["icon"]:
            self.save(absolute(details["icon"]), self.library.channel_file(channel))
        return details

    def channel(self, channel: str, mode: str) -> str:
        """One part of a channel: the next Flipnotes that are not saved yet, 100 at most. Newest first; when Sudomemo
        does not list all of them that way, the most popular ones as well."""
        doc = self.net.page(f"/channel/{channel}")
        details = self.channel_details(doc, channel)
        name, size = details["name"], details["flipnotes"]
        if not mode and size > PART:
            raise Asking
        self.site_files()
        orders = ("", "popular") if size > LISTED else ("",)
        with self.library.reading() as db:
            row = db.execute("SELECT read_order, read_page, read_at FROM channels WHERE id=?", (channel,)).fetchone()
        goal = (orders.index(row["read_order"]) if row["read_order"] in orders else 0, row["read_page"] or 1)
        complete = row["read_at"] and not row["read_page"]  # then only what is new since is looked for
        removed, unavailable = self.library.unwanted()
        skip = self.library.saved() | unavailable | set(self.data.get("failed") or ())
        tiles, at, ended = {}, (0, 1), False
        while True:
            fresh = [tile for tile in read_tiles(doc.one(".flipnote-grid"))
                     if tile["id"] not in skip and tile["id"] not in tiles and tile["fsid"] not in removed]
            tiles.update((tile["id"], tile) for tile in fresh)
            if len(tiles) >= PART:
                break
            order, page = at
            if at < goal and not fresh:
                at = goal  # newer ones are all here, so go on where the last part ended
            elif next_page(doc, page) and (fresh or not complete):
                at = (order, page + 1)
            elif order + 1 < len(orders) and not complete:
                at = (order + 1, 1)
            else:
                ended = True
                break
            self.report(message=f"{name}: looking for more on page {at[1]}")
            query = {**({"sort": orders[at[0]]} if at[0] else {}), **({"page": at[1]} if at[1] > 1 else {})}
            doc = self.net.page(f"/channel/{channel}" + (f"?{urllib.parse.urlencode(query)}" if query else ""), referer=f"{ORIGIN}/channel/{channel}")
            self.between()
        here, total = self.library.in_channel(channel), min(size, LISTED * len(orders))
        saved = self.part(list(tiles.values()), f"{ORIGIN}/channel/{channel}", *((here, max(total, here + 1)) if mode == "all" else ()))
        if ended:
            self.library.set_channel(channel, read_order="", read_page=0, **({} if self.data.get("failed") else {"read_at": now()}))
        else:
            self.library.set_channel(channel, read_order=orders[at[0]], read_page=at[1])
        here = self.library.in_channel(channel)
        if not ended and mode == "all":
            raise Later(f"{here:,} of about {max(total, here):,} saved. The next {PART} follow")
        return f"{name}: {plural(saved, 'Flipnote')} saved, {here:,} of {max(size, here):,} are here now.{self.trouble()}"

    def section(self, category: int, mode: str) -> str:
        """All channels of a category, one after another. First it is worked out how many there are, and then someone
        is asked, because that can be a lot. Which channels are still to do is kept with the job."""
        self.site_files()
        name = loads(self.library.meta("categories"), {}).get(str(category)) or CATEGORY_NAMES.get(category, f"Category {category}")
        if "channels" not in self.data:
            self.data["channels"] = self.section_channels(category, name)
            self.data["count"] = len(self.data["channels"])
            self.library.set_job(self.job["id"], data=json.dumps(self.data))
        if not self.data["count"]:
            raise Missing(f"Sudomemo lists no channels in {name}.")
        if not mode:
            raise Asking
        plain, amount = self.report, self.data["count"]
        while self.data["channels"]:
            channel, done = self.data["channels"][0], amount - len(self.data["channels"])
            self.report = lambda done=None, total=None, message=None, at=done: plain(
                done=at, total=amount, message=f"Channel {at + 1:,} of {amount:,}: {message}" if message else None)
            self.report(message="reading its page")
            before = self.library.in_channel(channel)
            try:
                self.channel(channel, "all")
            except Later as exc:
                self.section_saved(channel, before)
                raise Later(f"Channel {done + 1:,} of {amount:,}: {exc}") from None
            except (Paused, Refused):
                raise
            except Problem as exc:
                say(f"    [!] Channel {channel}: {exc}")
                self.data["closed"] = self.data.get("closed", 0) + 1
            self.section_saved(channel, before)
            self.data["channels"].pop(0)
            self.data["earlier"] = self.data.get("earlier", 0) + len(self.data.pop("failed", None) or ())  # those of the next one count apart
            self.library.set_job(self.job["id"], data=json.dumps(self.data))
            if self.data["channels"] and self.others_wait():
                raise Later(f"{done + 1:,} of {amount:,} channels saved")
        self.report = plain
        self.library.set_meta(**{f"section:{category}": now()})
        closed = f" {plural(self.data['closed'], 'channel')} could not be opened." if self.data.get("closed") else ""
        return f"{name}: {plural(amount, 'channel')} looked through, {plural(self.data.get('saved', 0), 'Flipnote')} saved.{closed}{self.trouble()}"

    def section_saved(self, channel: str, before: int) -> None:
        self.data["saved"] = self.data.get("saved", 0) + max(0, self.library.in_channel(channel) - before)
        self.library.set_job(self.job["id"], data=json.dumps(self.data))

    def section_channels(self, category: int, name: str) -> list[str]:
        """The channels of a category, the newest first: from its own page, for the Weekly Topics also from the search,
        which knows the old ones too, and the ones this library knows from Flipnotes and the news."""
        found, page = {}, 1
        while page < 200:
            self.report(message=f"Listing the channels of {name} ({len(found):,} so far)")
            listing = self.net.page(f"/categories/{category}" + (f"?page={page}" if page > 1 else ""), referer=ORIGIN + "/categories/")
            for channel in read_category(listing, category):
                found.setdefault(channel["id"], channel)
            if not next_page(listing, page):
                break
            page += 1
        page = 1
        while category == WEEKLY and page < 1000:
            self.report(message=f"Listing the channels of {name} ({len(found):,} so far)")
            listing = self.net.page("/search/?" + urllib.parse.urlencode({"q": "weekly topic", "mode": "channel", **({"page": page} if page > 1 else {})}), referer=ORIGIN + "/search/")
            for channel in read_found_channels(listing):
                if "weekly topic" in fold(channel["name"]):  # the search also looks in the descriptions
                    found.setdefault(channel["id"], {**channel, "category": category})
            self.between()
            if not next_page(listing, page):
                break
            page += 1
        for channel in found.values():
            self.library.new_channel(channel)
            if channel["icon"]:
                self.save(absolute(channel["icon"]), self.library.channel_file(channel["id"]))
        with self.library.reading() as db:
            known = [row[0] for row in db.execute("SELECT id FROM channels WHERE category=? ORDER BY position IS NULL, position, name", (category,))]
        return list(dict.fromkeys([*found, *known]))

    def others_wait(self) -> bool:
        """Does another job that reads from Sudomemo wait for its turn? One that was put behind this one does not count."""
        mine = "COALESCE((SELECT place FROM queue WHERE id=?), 0)"
        return bool(self.library.jobs(f"state='waiting' AND kind IN ({', '.join('?' * len(NETWORK))}) AND (place<{mine} OR (place={mine} AND turn<?))",
                                      *NETWORK, self.job.get("id"), self.job.get("id"), LAST))

    # news ----------------------------------------------------------------

    def news(self, article: str, mode: str) -> str:
        """Every article of Sudomemo's news, or one. With mode "notes", the Flipnotes shown in them as well."""
        if article and not self.data.get("read"):
            self.report(done=0, total=1, message="Reading the article")
            self.article(article)
            self.data["read"] = True
            self.data["lost"] = self.data.get("lost", 0) + self.finish_files()
            if mode != "notes":
                return f"“{self.news_title(article)}” saved.{self.trouble()}"
        elif not self.data.get("read"):
            self.news_list(mode == "full")
            since = self.job["run_at"] if mode == "full" else ""
            with self.library.reading() as db:
                rows = db.execute("SELECT id, title FROM news WHERE archived_at IS NULL OR archived_at<? ORDER BY published DESC, id", (since,)).fetchall()
            tried = set(self.data.get("tried") or ())  # by an earlier part of this job
            rows, before = [row for row in rows if row["id"] not in tried], self.data.get("articles", 0)
            total = before + len(rows)
            for position, row in enumerate(rows, 1):
                self.report(done=before + position - 1, total=total, message=f"Reading: {row['title']}")
                try:
                    self.article(row["id"])
                    self.data["articles"] = self.data.get("articles", 0) + 1
                except (Paused, Refused):
                    raise
                except Problem as exc:
                    say(f"    [!] {row['title']}: {exc}")
                    self.data["tried"] = [*(self.data.get("tried") or ()), row["id"]]
                self.between()
                if position % PART == 0 and position < len(rows) and self.others_wait():
                    self.news_files()
                    raise Later(f"{self.data.get('articles', 0):,} of {total:,} articles saved")
            self.report(done=total, total=total, message="Waiting for the last pictures")
            self.data["read"] = True
            self.news_files()
        if mode == "notes":
            home = f"{ORIGIN}/news/" + (f"{article}.htm" if article else "")
            return self.in_parts(lambda: self.library.unsaved_news(article), home, "the news")
        unread = f" {plural(len(self.data['tried']), 'article')} could not be read; start it again to try once more." if self.data.get("tried") else ""
        return f"News: {plural(self.data.get('articles', 0), 'new article')} saved.{unread}{self.trouble()}"

    def news_files(self) -> None:
        self.data["lost"] = self.data.get("lost", 0) + self.finish_files()
        self.library.set_job(self.job["id"], data=json.dumps(self.data))

    def news_title(self, article: str) -> str:
        with self.library.reading() as db:
            return db.execute("SELECT title FROM news WHERE id=?", (article,)).fetchone()[0]

    def news_list(self, everything: bool) -> None:
        """The titles of all articles, newest first. Once all were listed, it stops where the known ones begin."""
        if self.data.get("listed"):
            return
        page, complete, amount = 1, self.library.meta("news_listed"), 0
        while page < 2000:
            doc = self.net.page("/news/" + (f"?page={page}" if page > 1 else ""), referer=ORIGIN + "/news/")
            self.look("news", doc)
            articles = read_news_list(doc)
            with self.library.reading() as db:
                known = {row[0] for row in db.execute("SELECT id FROM news")}
            for article in articles:
                self.library.save_news(article)
                self.news_picture(article["banner"])
            amount += len(articles)
            self.report(message=f"Listing the news ({amount:,} articles)")
            self.between()
            if not next_page(doc, page) or not articles or (complete and not everything and all(article["id"] in known for article in articles)):
                break
            page += 1
        if amount:
            self.library.set_meta(news_listed=now())
        self.data["listed"] = True
        self.library.set_job(self.job["id"], data=json.dumps(self.data))

    def news_picture(self, url: str) -> None:
        if url and urllib.parse.urlsplit(url).netloc in HOSTS:
            self.save(url, self.library.news_file(url), ORIGIN + "/news/")

    def article(self, article: str) -> None:
        """One article with its pictures, and the thumbnails of the Flipnotes in it."""
        doc = self.net.page(f"/news/{article}.htm", referer=ORIGIN + "/news/")
        self.look("news", doc)
        info = read_article(doc, article)
        body = parse_html(info["body"])
        notes = notes_in_article(body)
        for url in pictures_in_article(body):
            self.news_picture(url)
        for note in notes:
            self.tile_pictures(note)
        for channel in channels_in_article(body):
            self.library.new_channel({**channel, "category": WEEKLY if fold(channel["name"]).startswith("weekly topic") else None})
            self.save(f"{ORIGIN}/theatre_assets/images/dynamic/channel/{channel['id']}.png", self.library.channel_file(channel["id"]))
        self.library.save_news({**info, "notes": json.dumps(notes, ensure_ascii=False)}, now())

    # playlists and shelves ---------------------------------------------

    def part(self, tiles: list[dict], home: str, before: int = 0, total: int = 0) -> int:
        """Save the first 100 of these Flipnotes. Returns how many are here now; the others are remembered as failed."""
        tiles = tiles[:PART]
        total = total or len(tiles)
        self.data["part"] = self.data.get("part", 0) + 1
        self.library.set_job(self.job["id"], data=json.dumps(self.data))
        self.report(done=before, total=total, message="Reading Flipnotes" if tiles else "Nothing new to read")
        self._flipnotes(tiles, home, before, total)
        self.report(message="Waiting for the last pictures")
        lost = self.finish_files()
        saved, unavailable = self.library.saved(), self.library.unwanted()[1]
        hidden = sum(tile["id"] in unavailable for tile in tiles)
        failed = [tile["id"] for tile in tiles if tile["id"] not in saved and tile["id"] not in unavailable]
        self.data.update(lost=self.data.get("lost", 0) + lost, hidden=self.data.get("hidden", 0) + hidden,
                         failed=(self.data.get("failed") or []) + failed)
        self.library.set_job(self.job["id"], data=json.dumps(self.data))
        return len(tiles) - len(failed) - hidden

    def trouble(self) -> str:
        """What a job could not save, for its summary."""
        parts = [(self.data.get("hidden"), "Flipnote", "not public any more"),
                 (self.data.get("earlier", 0) + len(self.data.get("failed") or ()), "Flipnote", "could not be read; start it again to try those once more"),
                 (self.data.get("lost"), "file", "could not be downloaded")]
        return "".join(f" {plural(amount, word)} {'is ' if amount == 1 and text.startswith('not') else 'are ' if text.startswith('not') else ''}{text}."
                       for amount, word, text in parts if amount)

    def lists(self, fsid: str) -> str:
        """The Flipnotes in playlists and on shelves, whoever made them: of one creator, or of everyone in the library."""
        return self.in_parts(lambda: self.library.unsaved(fsid), f"{ORIGIN}/user/{fsid}@DSi" if fsid else ORIGIN + "/")

    def playlist(self, playlist: str) -> str:
        """All Flipnotes of one playlist."""
        with self.library.reading() as db:
            row = db.execute("SELECT name, archived_at FROM playlists WHERE id=?", (playlist,)).fetchone()
        if row is None or (row["archived_at"] or "") < self.job["run_at"]:  # not read by an earlier part of this job
            self.report(message="Reading the playlist")
            self.read_list(playlist, ORIGIN + "/")
        return self.in_parts(lambda: self.library.unsaved(playlist=playlist), f"{ORIGIN}/playlist/{playlist}")

    def family(self, pack: str, mode: str) -> str:
        """The other Flipnotes in the genealogies of a job. Reading one can bring up more of them. That can be
        thousands, so then someone is asked first."""
        def unsaved() -> list[dict]:
            return self.library.unsaved_family(*pack.partition(":")[::2])
        todo = unsaved()
        if len(todo) > PART and not mode:
            self.library.set_job(self.job["id"], data=json.dumps({**self.data, "left": len(todo)}))
            raise Asking
        if mode == "part":
            self.site_files()
            saved = self.part(todo, ORIGIN + "/")
            return f"{plural(saved, 'Flipnote')} from genealogies saved, {len(unsaved()):,} more are known.{self.trouble()}"
        return self.in_parts(unsaved, ORIGIN + "/", "genealogies")

    def in_parts(self, unsaved, home: str, where: str = "playlists and shelves") -> str:
        self.site_files()

        def left() -> list[dict]:
            failed = set(self.data.get("failed") or ())
            return [tile for tile in unsaved() if tile["id"] not in failed]
        todo, before = left(), self.data.get("saved", 0)
        self.data["saved"] = before + self.part(todo, home, before, before + len(todo))
        self.library.set_job(self.job["id"], data=json.dumps(self.data))
        rest = left()  # shorter each time: what was tried is here, not public, or remembered as failed
        if rest:
            raise Later(f"{self.data['saved']:,} saved, {len(rest):,} to go")
        return f"{plural(self.data['saved'], 'Flipnote')} from {where} saved.{self.trouble()}"

    def single(self, flipnote: str) -> str:
        """One Flipnote someone asked for, or asked to read again."""
        self.report(done=0, total=1, message="Reading the Flipnote")
        self.site_files()
        with self.library.reading() as db:
            row = db.execute("SELECT fsid, title, stars FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
        self.flipnote({"id": flipnote, "fsid": row["fsid"] if row else "", "title": "", "name": "", "stars": row["stars"] if row else 0, "spinoff": 0}, ORIGIN + "/")
        self.data["lost"] = self.finish_files()
        with self.library.reading() as db:
            row = db.execute("SELECT title, author FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
        return f"“{row['title'] or flipnote}” by {row['author']} saved.{self.trouble()}"

    # creators ----------------------------------------------------------

    def listing(self, fsid: str, home: str, expected: int) -> list[dict]:
        """Every Flipnote in a Creator's Room, newest first."""
        tiles, page = {}, 0
        while page < 3000:
            page += 1
            doc = self.net.page(f"/user/{fsid}@DSi?all=1&page={page}", referer=home)
            fresh = [tile for tile in read_tiles(doc.one(".flipnote-grid")) if tile["fsid"] == fsid and tile["id"] not in tiles]
            tiles.update((tile["id"], tile) for tile in fresh)
            self.report(message=f"Listing Flipnotes ({len(tiles):,} of {expected:,})")
            self.between()
            if not fresh or not (next_page(doc, page) or len(tiles) < expected):
                break
        return list(tiles.values())

    def creator(self, fsid: str, mode: str, run_at: str) -> str:
        """Archive or update one creator. Returns a summary for the queue."""
        home = f"{ORIGIN}/user/{fsid}@DSi"
        self.report(message="Reading the profile")
        doc = self.net.page(f"/user/{fsid}@DSi")
        info = read_profile(doc, fsid)
        self.look("user", doc)
        if info["avatar"]["key"]:
            code = f"&mplus={info['avatar']['code']}" if info["avatar"]["code"] else ""
            self.save(f"{info['avatar']['url']}?size=xl{code}", self.library.file("portrait", fsid, info["avatar"]["key"]))
        self.profile_pictures(info)
        with self.library.reading() as db:
            finished = db.execute("SELECT complete FROM creators WHERE fsid=?", (fsid,)).fetchone()
        self.library.save_creator(info, run_at)
        whole = "flipnotes" in self.wants or mode == "full"  # otherwise only the profile, and what else was chosen
        listed = self.listing(fsid, home, info.get("listed") or 0) if whole else []
        self.site_files()
        with self.library.reading() as db:
            known = {row["id"]: dict(row) for row in db.execute(
                "SELECT id, stars, mp4, thumb, archived_at, gone FROM flipnotes WHERE fsid=?", (fsid,))}
        todo = [tile for tile in listed if self._wanted(tile, known.get(tile["id"]), mode, run_at)]
        self.report(done=0, total=len(todo), message="Reading Flipnotes" if todo else "Nothing new to read")
        failed, hidden = self._flipnotes(todo, home)
        others = []
        if "lists" in self.wants:
            self.playlists(info, home)
            others = self.library.unsaved(fsid)  # what their playlists and shelves hold by other people
        extra = later = 0
        if len(others) > PART:
            self.brake.rest(0)  # not when everything was cancelled just now
            self.library.follow("lists", fsid, 0, self.also())
            later = len(others)
        elif others:
            self.report(done=0, total=len(others), message="Reading the Flipnotes in playlists and on shelves")
            left, unavailable = self._flipnotes(others, home)
            extra = len(others) - len(left) - unavailable
        self.report(message="Waiting for the last pictures")
        lost = self.finish_files()
        complete = whole and len(listed) >= (info.get("listed") or 0)
        self.library.finish_creator(fsid, run_at, {tile["id"] for tile in listed} if complete else None, whole or bool(finished and finished[0]))
        summary = f"{info['name']}: " + (f"{plural(len(todo) - len(failed) - hidden, 'Flipnote')} read" if whole else "profile read")
        if len(todo) < len(listed):
            summary += f", {len(listed) - len(todo):,} already up to date"
        if extra:
            summary += f", and {extra:,} more from their playlists and shelves"
        if later:
            summary += f". {later:,} more in their playlists and on their shelves follow in parts"
        if failed or hidden:
            summary += f". {plural(len(failed) + hidden, 'Flipnote')} could not be read; Update tries again"
        if lost:
            summary += f". {plural(lost, 'file')} could not be downloaded"
        return summary + "."

    @staticmethod
    def _wanted(tile: dict, known: dict | None, mode: str, run_at: str) -> bool:
        if known is None or not known["archived_at"] or not known["mp4"] or not known["thumb"] or known["gone"]:
            return True
        if known["archived_at"] >= run_at:
            return False  # already read in this run, before it was interrupted
        return mode == "full" or known["stars"] != tile["stars"]

    def _flipnotes(self, tiles: list[dict], home: str, before: int = 0, total: int = 0) -> tuple[list[dict], int]:
        """Save these Flipnotes, and try those that did not work once more at the end. Returns the ones that still did
        not, and how many are not public."""
        total = total or len(tiles)
        failed, hidden = self._round(tiles, home, before, total)
        if failed:
            self.report(message=f"Trying {plural(len(failed), 'Flipnote')} again")
            self.again = True
            failed, more = self._round(failed, home, before + len(tiles) - len(failed), total)
            self.again, hidden = False, hidden + more
        return failed, hidden

    def _round(self, tiles: list[dict], home: str, before: int, total: int) -> tuple[list[dict], int]:
        """Three at a time."""
        failed, hidden, done = [], 0, before
        with ThreadPoolExecutor(max_workers=3, thread_name_prefix="flipnote") as workers:
            jobs = [(tile, workers.submit(self.flipnote, tile, home)) for tile in tiles]
            try:
                for tile, job in jobs:
                    try:
                        job.result()
                        done += 1
                        self.report(done=done, total=total, message=f"Saved: {tile['title'] or tile['id']}")
                    except Paused:
                        raise
                    except Missing as exc:
                        say(f"    [!] {tile['id']}: {exc}")
                        self.library.not_public(tile["id"])
                        hidden += 1
                    except Exception as exc:  # one odd page must not stop the others
                        say(f"    [!] {tile['id']}: {type(exc).__name__}: {exc}")
                        failed.append(tile)
                    self.between()
            except BaseException as exc:
                self.brake.pull(str(exc) or "Stopped.")
                for _tile, job in jobs:
                    job.cancel()
                raise
        return failed, hidden

    def flipnote(self, tile: dict, home: str) -> None:
        """One Flipnote with its files, stars and comments. Of a very long comment list only the beginning is read here,
        so that a Flipnote is saved after a few requests, whatever happens next."""
        flipnote, full = tile["id"], self.job.get("mode") == "full"
        path, url = f"/watch/{flipnote}", f"{ORIGIN}/watch/{flipnote}"
        doc = self.net.page(path, referer=home)
        info = read_watch(doc, flipnote)
        fsid = tile["fsid"] or info["fsid"]
        if not FSID.fullmatch(fsid):
            raise Problem("Sudomemo does not say who made it.")
        self.look("watch", doc)
        media = [self.save(info[f"{kind}_url"], self.library.file(kind, fsid, flipnote), url, again=self._changed(flipnote, info))
                 for kind in ("mp4", "thumb") if info[f"{kind}_url"]]
        stars = self.givers({"action": "starexpand", "filename": flipnote, "fsid": fsid}, url)

        with self.library.reading() as db:
            before = db.execute("SELECT comment_page, comments_top FROM flipnotes WHERE id=?", (flipnote,)).fetchone() or (0, 0)
        comments, comment_page, star_page, whole = None, 0, 0, False
        if "comments" in self.wants:
            comments, comment_page, star_page, whole = self.read_comments(doc, flipnote, before, full)

        family = []
        if info["genealogy"]:
            try:
                family = read_family(self.net.page(f"{path}/genealogy", referer=url))
            except Missing:
                pass
        self.known_channel(info)
        media += self.comment_pictures((comments or {}).values(), url)
        self.giver_pictures(stars)
        for future in media:
            future.result()
        if isinstance(tile.get("avatar"), dict):
            self.tile_pictures(tile)
        self.library.remember([{"fsid": fsid, "name": tile.get("name") or info["author"], "avatar": tile.get("avatar")}])
        info.update(spinoff=int(bool(tile["spinoff"] or info["original"])), tile_stars=tile["stars"])
        self.library.save_flipnote(fsid, info, stars, None if comments is None else list(comments.values()), family, now(), comment_page, star_page, whole)

    # comments ------------------------------------------------------------

    def read_comments(self, doc: Node, flipnote: str, before, full: bool) -> tuple[dict[int, dict], int, int, bool]:
        """The comments of a Flipnote, or the beginning of a long list. ``before``: how far an earlier visit came.
        Returns them, the pages to go on with (of the comments, and of who gave stars to them), and whether these are all."""
        path, url = f"/watch/{flipnote}", f"{ORIGIN}/watch/{flipnote}"
        known, page, comment_page, whole = self.library.comment_ids(flipnote), 1, 0, True
        latest = read_comments(doc)
        comments = {comment["id"]: comment for comment in latest}
        while next_page(doc, page):
            enough = page >= self.COMMENT_PAGES
            if (enough or not full) and self._reaches(latest, before[1]):
                whole = False  # everything further back is here already
                break
            if (enough or not full) and before[0] and all(comment["id"] in known for comment in latest):
                whole, comment_page = False, before[0]  # as far as an earlier visit came; that one goes on where it was
                break
            if enough:
                whole, comment_page = False, page + 1
                break
            page += 1
            doc = self.net.page(f"{path}?page={page}", referer=url)
            latest = read_comments(doc)
            if not any(comment["id"] not in comments for comment in latest):
                break
            for comment in latest:
                comments.setdefault(comment["id"], comment)
        star_page = self.comment_stars(flipnote, comments, whole, url, 1, self.STAR_PAGES)
        return comments, comment_page, star_page, whole

    @staticmethod
    def _reaches(comments, top: int | None) -> bool:
        """Did a page of the newest comments get to the ones that are all here? A pinned one is on top of every page."""
        return any(comment["id"] <= (top or 0) and not comment["pinned"] for comment in comments)

    def comment_stars(self, flipnote: str, comments: dict[int, dict], whole: bool, url: str, page: int, pages: int) -> int:
        """Who gave stars to comments. Sudomemo can list them by their stars, so this stops at the first without any
        instead of asking for each one. What it reads is added to ``comments``. Returns the page to go on with, or 0."""
        def look_up(comment: dict) -> dict | None:
            return self.givers({"action": "commentstarexpand", "comment_id": comment["id"], "fsid": comment["fsid"]}, url)

        if whole and len(comments) <= 10:  # these fit on one page, and lookups are cheaper than one more
            for comment in comments.values():
                comment["stars"] = look_up(comment) if comment["fsid"] else {}
            return 0
        for page in range(page, page + pages):
            doc = self.net.page(f"/watch/{flipnote}?sort=popular" + (f"&page={page}" if page > 1 else ""), referer=url)
            for listed in read_comments(doc):
                if not listed["fsid"] or (listed["pinned"] and page > 1):  # a pinned one is on top of every page
                    continue
                comment = comments.setdefault(listed["id"], listed)
                comment["stars"] = look_up(comment)
                if comment["stars"] == {} and not listed["pinned"]:
                    return 0
            if not next_page(doc, page):
                return 0
        return page + 1

    def comment_pictures(self, comments, url: str) -> list:
        """The pictures that belong to comments; returns the downloads of the drawn ones."""
        drawn = []
        for comment in comments:
            self.picture(comment)
            self.giver_pictures(comment.get("stars"))
            if comment["drawn_url"]:
                drawn.append(self.save(comment["drawn_url"], self.library.comment_file(comment["id"]), url))
        return drawn

    def givers(self, form: dict, url: str) -> dict | None:
        """Who gave stars. When only this is refused, its Flipnote is tried again later, and then does without."""
        try:
            return self.net.stars(form, url)
        except Refused:
            if self.again:
                return None
            raise

    def giver_pictures(self, stars: dict | None) -> None:
        for givers in (stars or {}).values():
            for giver in givers:
                self.picture(giver)

    def long_lists(self) -> str:
        """The rest of long comment lists. Every page is saved as it comes, so that stopping loses nothing, and other
        jobs go first."""
        done, failed, tried, pages, self.again = 0, [], set(), 0, True
        patience = 1 if (self.job.get("turn") or 0) >= LAST else 20  # pages before another job gets its turn
        while True:  # looked up again each time: meanwhile some may have been paused, and others resumed
            lists = [row for row in self.library.long_lists() if row["id"] not in tried]
            if not lists:
                break
            row, left = lists[0], done + sum(max(0, (row["comments"] or 0) - row["saved"]) for row in lists)
            flipnote, title = row["id"], row["title"] or row["id"]
            tried.add(flipnote)
            url, known = f"{ORIGIN}/watch/{flipnote}", self.library.comment_ids(flipnote)
            star_page, comment_page = row["star_page"], row["comment_page"]
            page = max(min(2, comment_page), comment_page - 1)  # one back: when some were deleted since, the others moved up
            try:
                while star_page > 0 or comment_page > 0:
                    comments: dict[int, dict] = {}
                    if star_page > 0:
                        star_page = self.comment_stars(flipnote, comments, False, url, star_page, 1)
                        marks = {"star_page": star_page}
                    else:
                        doc = self.net.page(f"/watch/{flipnote}?page={page}", referer=url)
                        comments = {comment["id"]: comment for comment in read_comments(doc)}
                        page += 1
                        more = next_page(doc, page - 1) and not self._reaches(comments.values(), row["comments_top"])
                        comment_page = page if comments and more else 0
                        marks = {"comment_page": comment_page}
                    for future in self.comment_pictures(comments.values(), url):
                        future.result()
                    wanted = self.library.add_comments(flipnote, list(comments.values()), **marks)
                    done += len(comments.keys() - known)
                    known |= comments.keys()
                    self.report(done=done, total=max(left, done, 1), message=f"{title}: {len(known):,} of {max(row['comments'] or 0, len(known)):,} comments", about=flipnote)
                    if not wanted:
                        tried.discard(flipnote)  # it may be resumed before this job ends
                        break
                    pages += 1
                    self.between()
                    if pages >= patience and self.others_wait():
                        raise Later(f"{title}: {len(known):,} of {max(row['comments'] or 0, len(known)):,} comments")
            except Missing:  # it was taken off the site
                self.library.add_comments(flipnote, [], comment_page=0, star_page=0)
            except Paused:
                raise
            except Problem as exc:
                say(f"    [!] {title}: {exc}")
                failed.append(title)
        self.finish_files()
        more = f" {plural(len(failed), 'list')} could not be read to the end; that is tried again the next time." if failed else ""
        return f"Long comment lists: {plural(done, 'more comment')} saved.{more}"

    def _changed(self, flipnote: str, info: dict) -> bool:
        """True when a Flipnote got (or lost) its memo+ version since it was saved."""
        with self.library.reading() as db:
            row = db.execute("SELECT memo_plus FROM flipnotes WHERE id=? AND mp4=1", (flipnote,)).fetchone()
        return row is not None and int(row[0] or 0) != info["memo_plus"]

    def profile_pictures(self, info: dict) -> None:
        data = info["data"]
        self.picture(info)
        self.site_image(data["theme"].get("image", ""))
        for flag in data["flags"]:
            self.site_image(f"/theatre_assets/images/flags/{flag['code']}.gif")
        for case in data["trophies"]:
            for item in case["items"]:
                self.site_image(item["image"])
        for shelf in data["shelves"]:
            for person in shelf["creators"]:
                self.picture(person)
                person["avatar"] = person["avatar"]["key"]
            for tile in shelf["tiles"]:
                self.tile_pictures(tile)
            for playlist in shelf["playlists"]:
                for tile in playlist["stack"]:
                    self.tile_pictures(tile)

    def tile_pictures(self, tile: dict) -> None:
        """The pictures of a Flipnote and of its creator, as shown in a list (a playlist or a shelf)."""
        if isinstance(tile.get("avatar"), dict):
            self.picture(tile)
            tile["avatar"] = tile["avatar"]["key"]
        code = f"&mplus={tile['code']}" if tile.get("code") else ""
        address = f"{ORIGIN}/theatre_assets/images/dynamic/thumbframe/{tile['fsid']}/{tile['id']}.png?size=xl{code}"
        if tile["fsid"]:
            self.save(address, self.library.file("thumb", tile["fsid"], tile["id"]))

    def playlists(self, info: dict, home: str) -> None:
        """The playlists of a creator, and those on their shelves, which may be someone else's."""
        wanted = {entry["id"]: entry["name"] for entry in info["data"]["playlists"]}
        for shelf in info["data"]["shelves"]:
            for entry in shelf["playlists"]:
                wanted.setdefault(entry["id"], entry["name"])
        for playlist, name in wanted.items():
            self.report(message=f"Reading the playlist {name}")
            try:
                self.read_list(playlist, home, info["fsid"])
            except Paused:
                raise
            except Problem as exc:
                say(f"    [!] Playlist {name}: {exc}")
            self.between()

    def read_list(self, playlist: str, home: str, owner: str = "") -> None:
        """What is in a playlist. ``owner``: whose it is when its page does not say."""
        result, page = None, 1
        while page < 1000:
            doc = self.net.page(f"/playlist/{playlist}" + (f"?page={page}" if page > 1 else ""), referer=home)
            part = read_playlist(doc, playlist)
            seen = {item["id"] for item in result["items"]} if result else set()
            fresh = [item for item in part["items"] if item["id"] not in seen]
            if result is None:
                result = part
            else:
                result["items"].extend(fresh)
            if not fresh or not next_page(doc, page):
                break
            page += 1
        result["fsid"] = result["fsid"] or owner
        for tile in result["items"]:
            self.tile_pictures(tile)
        self.library.remember([{"fsid": result["fsid"], "name": result["owner"]}] + result["items"])
        self.library.save_playlist(result, now())

    def finish_files(self) -> int:
        """Wait for background downloads; returns how many files could not be saved."""
        lost = 0
        while True:
            with self.guard:
                pending = list(self.saving.values())
            for future in pending:
                try:
                    lost += not future.result()
                except OSError:  # the disk
                    lost += 1
            with self.guard:
                if len(self.saving) == len(pending):
                    self.saving = {}
                    return lost
            lost = 0


# ------------------------------------------------ original files, merging, sharing

PPM_STEPS = (
    "In Firefox, install RexiMemo's add-on <b>Sudo2RexiMemo Migration Tool</b> (reximemo.net).",
    "Sign in to Sudomemo in Firefox and open your own Creator's Room.",
    "Click the add-on's <b>Migrate to RexiMemo!</b> button and wait until it finishes. Firefox saves a file ending in "
    "<b>.S2R</b> in your Downloads folder.",
    "Give that file to this program here.",
)
MAX_PPM = 32 * 1024 * 1024  # far larger than any real Flipnote


def read_s2r(path: Path) -> tuple[str, dict]:
    """(owner's FSID, manifest) of a RexiMemo .S2R package."""
    try:
        with zipfile.ZipFile(path) as package:
            if package.getinfo("manifest.json").file_size > 64 * 1024 * 1024:
                raise ValueError("its list is too large")
            manifest = json.loads(package.read("manifest.json").decode("utf-8"))
    except (OSError, KeyError, ValueError, zipfile.BadZipFile) as exc:
        raise Problem(f"{Path(path).name} is not a .S2R file from RexiMemo's migration tool ({exc}).") from exc
    if not isinstance(manifest, dict) or manifest.get("format") != "S2R" or not isinstance(manifest.get("flipnotes"), list):
        raise Problem(f"{Path(path).name} is not a .S2R file from RexiMemo's migration tool.")
    owner = fsid_in(manifest.get("user_id")) or fsid_in(Path(path).name)
    if not owner:
        raise Problem(f"{Path(path).name} does not say whose Flipnotes it holds.")
    return owner, manifest


def add_s2r(library: Library, path: Path, report=lambda **_: None) -> str:
    """Put the original .ppm files of a .S2R package into the library."""
    owner, manifest = read_s2r(Path(path))
    added = already = skipped = 0
    with zipfile.ZipFile(path) as package:
        names, records = set(package.namelist()), manifest["flipnotes"]
        for position, record in enumerate(records, 1):
            report(done=position, total=len(records), message="Copying original Flipnotes")
            flipnote = str(record.get("flipnote_id") or "").upper() if isinstance(record, dict) else ""
            member = str(record.get("ppm_file") or f"{flipnote}.ppm") if flipnote else ""
            if not FLIPNOTE.fullmatch(flipnote) or member not in names or package.getinfo(member).file_size > MAX_PPM:
                skipped += 1
                continue
            data = package.read(member)
            if not right_kind(".ppm", data[:4]):
                skipped += 1
                continue
            destination = library.file("ppm", owner, flipnote)
            if destination.is_file() and destination.read_bytes() == data:
                already += 1
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                partial = destination.with_suffix(".ppm.part")
                partial.write_bytes(data)
                replace_file(partial, destination)
                added += 1
            with library.writing() as db:
                row = db.execute("SELECT thumb FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
                if row:
                    db.execute("UPDATE flipnotes SET ppm=1 WHERE id=?", (flipnote,))
                else:  # Hidden or removed on the site: the original file is all there is.
                    title = str(record.get("title") or "")[:200]
                    upsert(db, "flipnotes", ("id",), {
                        "id": flipnote, "fsid": owner, "title": title, "description": esc(record.get("description") or ""),
                        "uploaded": upload_date(record.get("upload_date")), "badges": "[]", "original": "{}", "ppm": 1,
                        "frames": int.from_bytes(data[12:14], "little") + 1, "fold": fold(f"{title} {flipnote}")})
            thumb = library.file("thumb", owner, flipnote)
            if not thumb.is_file():
                picture = ppm_thumbnail(data)
                if picture:
                    thumb.parent.mkdir(parents=True, exist_ok=True)
                    thumb.write_bytes(picture)
                    with library.writing() as db:
                        db.execute("UPDATE flipnotes SET thumb=1 WHERE id=?", (flipnote,))
    with library.writing() as db:
        name = db.execute("SELECT name FROM people WHERE fsid=?", (owner,)).fetchone()
        db.execute("INSERT OR IGNORE INTO creators(fsid, name, data, fold) VALUES(?, ?, '{}', ?)",
                   (owner, name[0] if name else owner, fold(f"{name[0] if name else ''} {owner}")))
    parts = [f"{plural(added, 'original Flipnote')} added" if added or not already else "Nothing new"]
    if already:
        parts.append(f"{already:,} already here")
    if skipped:
        parts.append(f"{skipped:,} not in the package or unreadable")
    note = " The package says it is incomplete; the add-on can continue it." if manifest.get("incomplete") else ""
    return f"{Path(path).name}: {', '.join(parts)}.{note}"


def add_ppm_bundle(library: Library, path: Path, report=lambda **_: None) -> str:
    """Put the .ppm files from a plain .zip (or a folder of them) into the library, matched to their creator by
    Flipnote ID. The files are named <FLIPNOTE>.ppm, with the creator's FSID as the folder, or looked up by ID."""
    path = Path(path)
    package = None if path.is_dir() else zipfile.ZipFile(path)
    added = already = skipped = 0
    known: dict[str, str] = {}
    touched: set[str] = set()
    try:
        if package is None:
            members = [(p, p.stem.upper(), p.parent.name.upper(), p.stat().st_size)
                       for p in sorted(path.rglob("*.ppm")) if p.is_file()]
        else:
            members = []
            for info in package.infolist():
                name = info.filename.replace("\\", "/")
                if name.lower().endswith(".ppm") and not name.endswith("/"):
                    bits = name.split("/")
                    members.append((info, bits[-1][:-4].upper(), bits[-2].upper() if len(bits) >= 2 else "", info.file_size))
        for position, (ref, flipnote, parent, size) in enumerate(members, 1):
            report(done=position, total=len(members), message="Copying original Flipnotes")
            if not FLIPNOTE.fullmatch(flipnote) or size > MAX_PPM:
                skipped += 1
                continue
            fsid = parent if FSID.fullmatch(parent) else ""
            if not fsid:
                if flipnote not in known:
                    with library.reading() as db:
                        row = db.execute("SELECT fsid FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
                    known[flipnote] = row[0] if row else ""
                fsid = known[flipnote]
            if not FSID.fullmatch(fsid or ""):
                skipped += 1
                continue
            data = ref.read_bytes() if package is None else package.read(ref)
            if not right_kind(".ppm", data[:4]):
                skipped += 1
                continue
            destination = library.file("ppm", fsid, flipnote)
            if destination.is_file() and destination.read_bytes() == data:
                already += 1
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                partial = destination.with_suffix(".ppm.part")
                partial.write_bytes(data)
                replace_file(partial, destination)
                added += 1
            touched.add(fsid)
            with library.writing() as db:
                row = db.execute("SELECT thumb FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
                if row:
                    db.execute("UPDATE flipnotes SET ppm=1 WHERE id=?", (flipnote,))
                else:  # hidden or removed on the site: the original file is all there is
                    upsert(db, "flipnotes", ("id",), {"id": flipnote, "fsid": fsid, "title": "", "ppm": 1, "badges": "[]",
                           "original": "{}", "frames": int.from_bytes(data[12:14], "little") + 1, "fold": fold(flipnote)})
            thumb = library.file("thumb", fsid, flipnote)
            if not thumb.is_file():
                picture = ppm_thumbnail(data)
                if picture:
                    thumb.parent.mkdir(parents=True, exist_ok=True)
                    thumb.write_bytes(picture)
                    with library.writing() as db:
                        db.execute("UPDATE flipnotes SET thumb=1 WHERE id=?", (flipnote,))
    finally:
        if package is not None:
            package.close()
    if touched:
        with library.writing() as db:
            have = {r[0] for r in db.execute("SELECT fsid FROM creators")}
            pnames = {r[0]: r[1] for r in db.execute("SELECT fsid, name FROM people")}
            for fsid in sorted(touched - have):
                name = pnames.get(fsid, fsid)
                db.execute("INSERT OR IGNORE INTO creators(fsid, name, data, fold) VALUES(?, ?, '{}', ?)",
                           (fsid, name, fold(f"{name} {fsid}")))
    parts = [f"{plural(added, 'original Flipnote')} added" if added or not already else "Nothing new"]
    if already:
        parts.append(f"{already:,} already here")
    if skipped:
        parts.append(f"{skipped:,} skipped")
    return f"{path.name}: {', '.join(parts)}."


def add_originals(library: Library, path: Path, report=lambda **_: None) -> str:
    """Add original .ppm files, from a RexiMemo .S2R package or from a plain .zip or folder of .ppm files."""
    path = Path(path)
    is_s2r = path.is_file() and (path.suffix.lower() == ".s2r"
                                 or (zipfile.is_zipfile(path) and "manifest.json" in set(zip_names(path))))
    if is_s2r:
        return add_s2r(library, path, report)
    return add_ppm_bundle(library, path, report)


def package_mark(path: Path) -> str:
    """Recognises a package that was added before."""
    info = path.stat()
    return f"{path.name}|{info.st_size}|{int(info.st_mtime)}"


def upload_date(value) -> str:
    moment = parse_time(value)
    return moment.replace(tzinfo=None).isoformat(timespec="seconds") if moment else ""


def ppm_thumbnail(data: bytes) -> bytes:
    """The 64x48 preview inside a Flipnote Studio file, as a PNG (enlarged 4 times)."""
    import zlib
    tiles = data[0xA0:0xA0 + 1536]
    if len(tiles) < 1536:
        return b""
    palette = ["ffffff", "525252", "ffffff", "9c9c9c", "ff4844", "c8514f", "ffadac", "00ff00",
               "4840ff", "514fb8", "adabff", "00ff00", "b657b7", "00ff00", "00ff00", "00ff00"]
    pixels = [bytearray(64) for _row in range(48)]
    for index in range(1536):
        tile, inside = divmod(index, 32)
        x, y = (tile % 8) * 8 + (inside % 4) * 2, (tile // 8) * 8 + inside // 4
        pixels[y][x], pixels[y][x + 1] = tiles[index] & 15, tiles[index] >> 4
    rows = b"".join((b"\0" + bytes(value for value in row for _repeat in range(4))) * 4 for row in pixels)

    def chunk(kind: bytes, body: bytes) -> bytes:
        return len(body).to_bytes(4, "big") + kind + body + zlib.crc32(kind + body).to_bytes(4, "big")
    header = (256).to_bytes(4, "big") + (192).to_bytes(4, "big") + bytes([8, 3, 0, 0, 0])
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"PLTE", bytes.fromhex("".join(palette)))
            + chunk(b"IDAT", zlib.compress(rows, 9)) + chunk(b"IEND", b""))


def library_in(folder: Path) -> Path:
    """The library a chosen folder means: the folder itself, or the only library directly inside it."""
    if (folder / DB_NAME).is_file():
        return folder
    inner = sorted(item for item in folder.iterdir() if item.is_dir() and (item / DB_NAME).is_file())
    if len(inner) > 1:
        raise Problem(f"{folder} holds {len(inner)} libraries ({', '.join(item.name for item in inner[:5])}). Choose one of them.")
    if not inner:
        raise Problem(f"There is no Offline Sudomemo library in {folder}. Choose the folder that has {DB_NAME} in it.")
    return inner[0]


class Source:
    """Another library to merge from: a folder, or a .zip of one. It is only read, never run or changed."""

    def __init__(self, path: Path):
        self.path = Path(path).expanduser()
        self.package, self.prefix, self.folder = None, "", None
        self.scratch = Path(tempfile.mkdtemp(prefix="offline_sudomemo_"))
        try:
            if self.path.is_file() and self.path.name == DB_NAME:
                self.path = self.path.parent
            if self.path.is_dir():
                self.folder = library_in(self.path)
                for suffix in ("", "-wal"):
                    if (self.folder / (DB_NAME + suffix)).is_file():
                        shutil.copyfile(self.folder / (DB_NAME + suffix), self.scratch / (DB_NAME + suffix))
            elif zipfile.is_zipfile(self.path):
                self.package = zipfile.ZipFile(self.path)
                names = [name for name in self.package.namelist() if name == DB_NAME or name.endswith("/" + DB_NAME)]
                if not names:
                    raise Problem(f"{self.path.name} does not contain an Offline Sudomemo library.")
                if any(info.flag_bits & 1 for info in self.package.infolist()):
                    raise Problem(f"{self.path.name} is protected with a password. Unpack it first, then choose the folder.")
                main = min(names, key=len)
                self.prefix = main[:-len(DB_NAME)]
                self.names = {name for name in self.package.namelist() if name.startswith(self.prefix)}
                for suffix in ("", "-wal"):
                    if main + suffix in self.names:
                        with self.package.open(main + suffix) as member, open(self.scratch / (DB_NAME + suffix), "wb") as out:
                            shutil.copyfileobj(member, out)
            else:
                raise Problem(f"{self.path} is not a library folder or a .zip of one.")
            self.db = sqlite3.connect(self.scratch / DB_NAME)
            self.db.row_factory = sqlite3.Row
            self.db.execute("PRAGMA trusted_schema=OFF")
            self.tables = {row[0] for row in self.db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            if not {"creators", "flipnotes"} <= self.tables:
                raise Problem(f"{self.path.name} is not an Offline Sudomemo library.")
        except (sqlite3.DatabaseError, zipfile.BadZipFile, NotImplementedError) as exc:
            self.close()
            raise Problem(f"The library in {self.path.name} cannot be read ({exc}). If it is a .zip, unpack it and choose the folder.") from exc
        except BaseException:
            self.close()
            raise

    def close(self) -> None:
        if getattr(self, "db", None):
            self.db.close()
        if self.package:
            self.package.close()
        shutil.rmtree(self.scratch, ignore_errors=True)

    def rows(self, table: str):
        return self.db.execute(f"SELECT * FROM {table}") if table in self.tables else iter(())

    def pick(self, table: str, columns: str, where: str = "") -> list:
        """Some columns of a table; nothing when this library does not have them."""
        try:
            return self.db.execute(f"SELECT {columns} FROM {table} {where}").fetchall()
        except sqlite3.OperationalError:
            return []

    def copy(self, relative: str, destination: Path) -> bool:
        """Copy one file, unless it is here already. ``relative`` is always worked out by this program."""
        if destination.is_file():
            return False
        if self.package:
            name = f"{self.prefix}files/{relative}"
            if name not in self.names:
                return False
            opened = self.package.open(name)
        else:
            path = self.folder / "files" / relative
            if not path.is_file() or path.is_symlink():
                return False
            opened = open(path, "rb")
        destination.parent.mkdir(parents=True, exist_ok=True)
        partial = destination.with_name(destination.name + ".part")
        try:
            with opened as source, open(partial, "wb") as out:
                start = source.read(64)
                if not right_kind(destination.suffix, start):
                    return False
                out.write(start)
                shutil.copyfileobj(source, out, 1024 * 1024)
            replace_file(partial, destination)
            return True
        finally:
            remove_quietly(partial)

    def site_files(self) -> list[str]:
        if self.package:
            start = f"{self.prefix}files/"
            found = [name[len(start):] for name in self.names if name.startswith(start + "site/") and not name.endswith("/")]
        else:
            root = self.folder / "files"
            found = [path.relative_to(root).as_posix() for path in (root / "site").rglob("*") if path.is_file()]
        return [name for name in found if re.fullmatch(r"site(?:/[0-9A-Za-z_@+-][0-9A-Za-z._@+-]*)+", name)
                and os.path.splitext(name)[1] in SITE_TYPES]


SITE_TYPES = {".css", ".png", ".gif", ".jpg", ".jpeg", ".webp", ".svg", ".woff", ".woff2", ".ico"}
_KEY_RULES = {
    "creators": {"fsid": FSID}, "creator_history": {"fsid": FSID}, "flipnotes": {"id": FLIPNOTE, "fsid": FSID},
    "flipnote_history": {"id": FLIPNOTE}, "comments": {"id": DIGITS, "flipnote": FLIPNOTE}, "people": {"fsid": FSID},
    "channels": {"id": DIGITS}, "news": {"id": NEWS}, "playlists": {"id": DIGITS}, "songs": {"id": DIGITS}, "family": {"id": FLIPNOTE},
    "collections": {"id": GROUP}, "collected": {"collection": GROUP, "kind": re.compile("creator|flipnote"), "target": re.compile(r"\w{16,40}")},
}

_TILE = {"id": "", "title": "", "fsid": "", "name": "", "avatar": "", "stars": 0, "memo_plus": 0, "spinoff": 0, "code": ""}
_LISTS = {  # what this program keeps as a list inside a row; nothing else is taken over from someone else's library
    "creators": {"data": {
        "stats": [{"label": "", "icon": "", "text": ""}], "links": [{"url": "", "text": "", "icon": ""}],
        "shelves": [{"title": "", "icon": "", "creators": [{"fsid": "", "name": "", "avatar": ""}], "tiles": [_TILE],
                     "playlists": [{"id": "", "name": "", "stack": [{"fsid": "", "id": "", "code": ""}]}]}],
        "trophies": [{"title": "", "icon": "", "items": [{"image": "", "title": ""}]}], "playlists": [{"id": "", "name": ""}],
        "flags": [{"code": "", "name": ""}], "flags_text": "", "theme": {"name": "", "image": ""}}},
    "flipnotes": {"badges": [{"text": "", "icon": "", "url": "", "class": ""}], "original": {"html": "", "id": "", "fsid": ""}},
    "playlists": {"items": [_TILE]},
    "news": {"notes": [{"id": "", "fsid": "", "title": ""}]},
    "songs": {"links": [{"url": "", "text": ""}]},
}


def shaped(value, shape):
    """``value`` with only the parts that ``shape`` has, each of the right kind."""
    if isinstance(shape, dict):
        return {key: shaped(value[key], shape[key]) for key in value if key in shape} if isinstance(value, dict) else {}
    if isinstance(shape, list):
        return [shaped(item, shape[0]) for item in value if isinstance(item, type(shape[0]))] if isinstance(value, list) else []
    if isinstance(shape, int):
        return value if isinstance(value, int) and abs(value) < 10 ** 15 else 0
    return value.encode("utf-8", "replace").decode("utf-8") if isinstance(value, str) else ""


def only_in_lists(creators: list[dict], playlists: list[dict], news: list[dict]) -> tuple[set, set]:
    """(FSID, picture) of people, and (FSID, Flipnote), that are shown on a profile's shelves, in a playlist or in the news."""
    shelves = [shelf for row in creators for shelf in loads(row.get("data"), {}).get("shelves", [])]
    tiles = [tile for shelf in shelves for tile in shelf.get("tiles", [])]
    tiles += [tile for shelf in shelves for playlist in shelf.get("playlists", []) for tile in playlist.get("stack", [])]
    tiles += [tile for row in playlists for tile in loads(row.get("items"), [])]
    tiles += [note for row in news for note in loads(row.get("notes"), [])]
    people = {(person.get("fsid", ""), person.get("avatar", "")) for shelf in shelves for person in shelf.get("creators", [])}
    people |= {(tile.get("fsid", ""), tile.get("avatar", "")) for tile in tiles}
    return ({pair for pair in people if FSID.fullmatch(pair[0]) and PICTURE.fullmatch(pair[1])},
            {pair for pair in {(tile.get("fsid", ""), tile.get("id", "")) for tile in tiles}
             if FSID.fullmatch(pair[0]) and FLIPNOTE.fullmatch(pair[1])})


def clean_row(table: str, row: sqlite3.Row, columns: dict) -> dict | None:
    """A row from someone else's library with every value checked; None when its keys are not valid."""
    result, lists = {}, _LISTS.get(table, {})
    for name in row.keys():
        kind, value = columns.get(name), row[name]
        if kind is None:
            continue
        if value and name in lists:
            value = json.dumps(shaped(loads(str(value)[:20_000_000], type(lists[name])()), lists[name]), ensure_ascii=False)
        elif value is not None:
            try:
                value = int(value) if kind == "INTEGER" else float(value) if kind == "REAL" else str(value)[:200000]
            except (TypeError, ValueError, OverflowError):
                value = None
            if kind == "INTEGER" and value is not None and abs(value) >= 2 ** 63:
                value = None
        result[name] = value
    for name, rule in _KEY_RULES[table].items():
        if not rule.fullmatch(str(result.get(name) or "")):
            return None
    if result.get("avatar") and not PICTURE.fullmatch(result["avatar"]):
        result["avatar"] = ""
    for name, rule in (("channel", DIGITS), ("song", DIGITS), ("parent", FLIPNOTE)):
        if result.get(name) and not rule.fullmatch(result[name]):
            result[name] = ""
    for name in ("archived_at", "seen_at"):
        if result.get(name) and not parse_time(result[name]):
            return None
    if table == "flipnotes":
        if not parse_time(result.setdefault("comments_at", result.get("archived_at"))):  # older versions did not note it apart
            result["comments_at"] = None
        for name in ("comment_page", "star_page"):
            result[name] = result.get(name) if abs(result.get(name) or 0) < 10 ** 6 else 0
    for name in ("read_order", "read_page", "read_at"):  # how far they got with a channel says nothing about this library
        result.pop(name, None)
    return result


def merge_library(library: Library, path: Path, report=lambda **_: None) -> str:
    """Add everything from another library: the newer copy of each thing is shown, older numbers stay to compare."""
    source = Source(path)
    try:
        if source.folder and source.folder.resolve() == library.folder:
            raise Problem("That is this same library.")
        return _merge(library, source, report)
    except (sqlite3.DatabaseError, zipfile.BadZipFile, NotImplementedError) as exc:
        raise Problem(f"The library in {source.path.name} is damaged ({exc}), so nothing in your lists was changed. "
                      "Ask for a new copy of it.") from exc
    finally:
        source.close()


def who_is_in(path: Path) -> tuple[list[dict], dict[str, str]]:
    """The creators in another library, with how much of each it holds, and {Flipnote: FSID} of what it has by others."""
    source = Source(path)
    try:
        held = {row[0]: row[1:] for row in source.db.execute("SELECT fsid, COUNT(*), COUNT(NULLIF(ppm, 0)) FROM flipnotes GROUP BY fsid")}
        people = [{"fsid": fsid, "name": str(name or fsid)[:60], "archived_at": str(archived_at or ""), "flipnotes": held.get(fsid, (0, 0))[0],
                   "originals": held.get(fsid, (0, 0))[1]}
                  for fsid, name, archived_at in source.db.execute("SELECT fsid, name, archived_at FROM creators ORDER BY name")
                  if FSID.fullmatch(str(fsid))]
        others = {str(row[0]): str(row[1]) for row in source.db.execute("SELECT id, fsid FROM flipnotes WHERE fsid NOT IN (SELECT fsid FROM creators WHERE fsid IS NOT NULL)")}
        return people, others
    finally:
        source.close()


def usual_places() -> list[Path]:
    """The Downloads and Desktop folders, wherever this computer keeps them; Downloads comes first."""
    home, places = Path.home(), []
    if os.name == "nt":
        import winreg
        try:
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Explorer\User Shell Folders") as key:
                for name in ("{374DE290-123F-4565-9164-39C4925E467B}", "Desktop"):
                    try:
                        places.append(Path(os.path.expandvars(winreg.QueryValueEx(key, name)[0])))
                    except OSError:
                        pass  # not set: the folders below will do
        except OSError:
            pass
    else:
        try:
            text = (home / ".config" / "user-dirs.dirs").read_text(encoding="utf-8")
        except (OSError, ValueError):
            text = ""
        places = [Path(re.search(rf'(?m)^XDG_{kind}_DIR="([^"]+)"', text).group(1).replace("$HOME", str(home)))
                  for kind in ("DOWNLOAD", "DESKTOP") if f'XDG_{kind}_DIR="' in text]
    return list(dict.fromkeys([*places, home / "Downloads", home / "Desktop"]))


def lying_around(library: Library) -> list[tuple[Path, str]]:
    """.S2R files and what look like other libraries in the usual places, newest first, each with a mark that changes with it."""
    found = {}
    for place in dict.fromkeys([*usual_places(), library.folder.parent, library.folder]):
        try:
            with os.scandir(place) as entries:
                entries = [(Path(entry.path), entry.is_dir()) for entry in entries]
        except OSError:
            continue  # no such folder, or it may not be read
        for path, is_folder in entries:
            name = path.name.lower()
            try:
                if name.endswith(".s2r") or (name.endswith(".zip") and "sudomemo" in name):
                    info = path.stat()
                    if info.st_size and not getattr(info, "st_file_attributes", 0) & 0x401000:  # not one that is only in the cloud
                        found[path.resolve()] = (info.st_mtime, package_mark(path))
                elif is_folder:  # unpacking a .zip often makes a folder inside a folder
                    inner = next((item for item in (path, path / path.name, path / FOLDER_NAME) if (item / DB_NAME).is_file()), None)
                    if inner and inner.resolve() != library.folder:
                        info = (inner / DB_NAME).stat()
                        found[inner.resolve()] = (info.st_mtime, f"{inner}|{info.st_size}|{info.st_mtime_ns}")
            except OSError:
                continue  # gone again, or not readable
    return [(path, found[path][1]) for path in sorted(found, key=found.get, reverse=True)[:12]]


def _merge(library: Library, source: Source, report) -> str:
    report(message="Reading the other library")
    with library.reading() as db:
        columns = {table: {row["name"]: row["type"] for row in db.execute(f"PRAGMA table_info({table})")} for table in _KEY_RULES}
        removed = {row[0] for row in db.execute("SELECT fsid FROM removed")}

    def rows(table):
        for row in source.rows(table):
            clean = clean_row(table, row, columns[table])
            if clean is not None:
                yield clean

    creators = [row for row in rows("creators") if row["fsid"] not in removed]
    skipped = sum(1 for row in rows("creators") if row["fsid"] in removed)
    flipnotes = [row for row in rows("flipnotes") if row["fsid"] not in removed]
    owners = {row["id"]: row["fsid"] for row in flipnotes}
    tops = dict(source.pick("comments", "flipnote, MAX(id)", "GROUP BY flipnote"))
    if not source.pick("flipnotes", "comments_top", "LIMIT 1"):  # from an older version, which always read all comments
        for row in flipnotes:
            row["comments_top"] = tops.get(row["id"]) if row.get("archived_at") and isinstance(tops.get(row["id"]), int) else None

    # Files first, so the database never points at something that is not there.
    files = [(f"{kind}/{row['fsid']}/{row['id']}.{_FILE_TYPES[kind]}", library.file(kind, row["fsid"], row["id"]))
             for row in flipnotes for kind in ("mp4", "ppm", "thumb")]
    pictures = {(row["fsid"], row.get("avatar")) for table in ("people", "creators", "comments") for row in rows(table)
                if row.get("avatar") and FSID.fullmatch(row.get("fsid") or "")}
    friends, listed = only_in_lists(creators, [row for row in rows("playlists") if row.get("fsid") not in removed], list(rows("news")))
    pictures |= friends
    files += [(f"thumb/{fsid}/{flipnote}.{_FILE_TYPES['thumb']}", library.file("thumb", fsid, flipnote))
              for fsid, flipnote in sorted(listed) if flipnote not in owners and fsid not in removed]
    files += [(f"avatar/{fsid}/{key}.png", library.file("avatar", fsid, key)) for fsid, key in sorted(pictures)]
    files += [(f"portrait/{row['fsid']}/{row['avatar']}.png", library.file("portrait", row["fsid"], row["avatar"]))
              for row in creators if row.get("avatar")]
    files += [(library.comment_file(row["id"]).relative_to(library.files).as_posix(), library.comment_file(row["id"]))
              for row in rows("comments") if row.get("drawn") and row["flipnote"] in owners]
    files += [(f"channel/{row['id']}.png", library.channel_file(row["id"])) for row in rows("channels")]
    news = {url for row in rows("news") for url in (row.get("banner"), *pictures_in_article(parse_html(row.get("body") or ""))) if url}
    files += [(library.news_file(url).relative_to(library.files).as_posix(), library.news_file(url)) for url in sorted(news)]
    files += [(name, library.files / name) for name in source.site_files()]
    copied = 0
    for position, (relative, destination) in enumerate(files, 1):
        copied += source.copy(relative, destination)
        if position % 25 == 0 or position == len(files):
            report(done=position, total=len(files), message=f"Copying files ({copied:,} new)")

    report(message="Merging the lists")
    new_articles = 0
    with library.writing() as db:  # compared only now: something may have been archived while the files were copied
        before = {row[0]: row[1] or "" for row in db.execute("SELECT fsid, archived_at FROM creators")}
        mine = {row["id"]: dict(row) for row in db.execute("SELECT id, archived_at, comments_top, comments_at, comment_page, star_page FROM flipnotes")}
        newer = {row["id"] for row in flipnotes if row["id"] not in mine or (row.get("archived_at") or "") > (mine[row["id"]]["archived_at"] or "")}
        for row in creators:
            row["fold"] = fold(f"{row.get('name') or ''} {row['fsid']}")
            if row["fsid"] not in before or (row.get("archived_at") or "") > before[row["fsid"]]:
                upsert(db, "creators", ("fsid",), row)
        for row in rows("creator_history"):
            if row["fsid"] not in removed and row.get("archived_at"):
                insert_new(db, "creator_history", row)
        for row in flipnotes:
            row.update(hot=hot_score(row.get("stars"), row.get("uploaded"), row.get("archived_at")),
                       fold=fold(f"{row.get('title') or ''} {plain_text(row.get('description') or '')} "
                                 f"{row.get('short_id') or ''} {row['id']}"))
            for kind in ("mp4", "ppm", "thumb"):
                row[kind] = int(library.file(kind, row["fsid"], row["id"]).is_file())
            for name in ("comments_top", "comments_at"):  # afterwards the comments of both are here
                row[name] = max(filter(None, (row.get(name), mine.get(row["id"], {}).get(name))), default=None)
            if row["id"] in newer:
                # The rest of a long comment list in their library is only read when someone asks for it here.
                sign = 1 if any((mine.get(row["id"], {}).get(name) or 0) > 0 for name in ("comment_page", "star_page")) else -1
                row.update((name, sign * abs(row.get(name) or 0)) for name in ("comment_page", "star_page"))
                upsert(db, "flipnotes", ("id",), row)
            else:
                db.execute("UPDATE flipnotes SET mp4=?, ppm=?, thumb=?, comments_top=?, comments_at=? WHERE id=?",
                           (row["mp4"], row["ppm"], row["thumb"], row["comments_top"], row["comments_at"], row["id"]))
        for row in rows("flipnote_history"):
            if row["id"] in owners and row.get("archived_at"):
                insert_new(db, "flipnote_history", row)
        replaced = set()
        for row in rows("comments"):
            if row["flipnote"] in owners and row.get("id"):
                row["fold"] = fold(f"{plain_text(row.get('text') or '')} {row.get('drawn_alt') or ''} {row.get('name') or ''}")
                if row["flipnote"] in newer:
                    replaced.add(f"c{row['id']}")
                upsert(db, "comments", ("id",), row, newer="archived_at")
        replaced |= newer
        for target in replaced:
            db.execute("DELETE FROM givers WHERE target=?", (target,))
        for target, color, fsid, amount in source.pick("givers", "target, color, fsid, count"):
            if target in replaced and color in STAR_COLORS and FSID.fullmatch(str(fsid)) and isinstance(amount, int):
                db.execute("INSERT OR REPLACE INTO givers VALUES(?, ?, ?, ?)", (target, color, fsid, amount))
        for row in rows("people"):
            row["fold"] = fold(f"{row.get('name') or ''} {row['fsid']}")
            upsert(db, "people", ("fsid",), row, newer="seen_at")
        for table in ("channels", "playlists"):
            for row in rows(table):
                if table == "playlists" and row.get("fsid") in removed:
                    continue
                row["fold"] = fold(f"{row.get('name') or ''} {row.get('description') or ''}")
                upsert(db, table, ("id",), row, newer="archived_at")
        for row in rows("news"):
            before_news = db.execute("SELECT archived_at FROM news WHERE id=?", (row["id"],)).fetchone()
            new_articles += bool(row.get("archived_at") and not (before_news and before_news[0]))
            row["fold"] = news_fold(row)
            upsert(db, "news", ("id",), row, newer="archived_at")
        for row in rows("songs"):
            row.update(fold=fold(row.get("title")), artist_fold=fold(row.get("artist")))
            insert_new(db, "songs", row)
        for row in rows("family"):
            upsert(db, "family", ("id",), row, newer="seen_at")
        for row in flipnotes:  # where theirs had every comment and mine did not, all are here now
            if row["id"] not in newer and row.get("archived_at") and not row.get("comment_page") and not row.get("star_page"):
                db.execute("UPDATE flipnotes SET comment_page=0, star_page=0 WHERE id=? AND (comment_page<0 OR star_page<0) "
                           "AND comments<=(SELECT COUNT(*) FROM comments WHERE flipnote=flipnotes.id)", (row["id"],))
        library._ask_about(db)
        for (fsid, name) in db.execute("SELECT fsid, name FROM creators").fetchall():
            names = [row[0] for row in db.execute("SELECT DISTINCT author FROM flipnotes WHERE fsid=?", (fsid,)) if row[0]]
            db.execute("UPDATE creators SET fold=? WHERE fsid=?", (fold(" ".join([name or "", fsid, *names])), fsid))
        if not db.execute("SELECT 1 FROM meta WHERE key LIKE 'look:%'").fetchone():
            for key, value in source.pick("meta", "key, value", "WHERE key LIKE 'look:%'"):
                if clean_look(value):
                    upsert(db, "meta", ("key",), {"key": str(key)[:40], "value": clean_look(value)})
        db.execute("DELETE FROM unavailable WHERE id IN (SELECT id FROM flipnotes)")
        new_groups = merge_groups(library, db, list(rows("collections")), list(rows("collected")), removed)
    fresh = sum(1 for row in creators if row["fsid"] not in before)
    new_flipnotes = sum(1 for row in flipnotes if row["id"] not in mine)
    summary = (f"{plural(fresh, 'new creator')} and {plural(new_flipnotes, 'new Flipnote')} added; "
               f"{plural(len(newer) - new_flipnotes, 'Flipnote')} replaced by a newer copy; {plural(copied, 'file')} copied.")
    if new_articles:
        summary += f" {plural(new_articles, 'news article')} added."
    if new_groups:
        summary += f" {plural(new_groups, 'group')} added."
    if skipped:
        summary += f" {plural(skipped, 'creator')} you removed earlier left out."
    return summary


def merge_groups(library: Library, db: sqlite3.Connection, groups: list[dict], things: list[dict], removed: set) -> int:
    """Their groups beside mine. The same group in both, from an earlier merge, gets what is in either; one that only has
    the same name as another stays apart from it. Returns how many are new."""
    mine = {row["id"]: dict(row) for row in db.execute("SELECT * FROM collections")}
    taken, new = set(), 0
    for row in groups:
        known = mine.get(row["id"])
        if row.get("gone") or (known and known["gone"]):
            continue
        try:
            name = plain = group_name(row.get("name") or "")
        except Problem:
            continue
        stamp = row["changed_at"] if parse_time(row.get("changed_at")) else now()
        taken.add(row["id"])
        if known and stamp <= (known["changed_at"] or ""):
            continue
        number_ = 1
        while library.group_named(db, name, row["id"]):
            number_ += 1
            name = f"{plain[:GROUP_LENGTH - 8]} ({number_})"
        upsert(db, "collections", ("id",), {"id": row["id"], "name": name, "note": (row.get("note") or "")[:GROUP_NOTE], "changed_at": stamp, "gone": 0, "fold": fold(name),
                                           **({} if known else {"made_at": row["made_at"] if parse_time(row.get("made_at")) else stamp})})
        new += not known
    for row in things:
        rule = FSID if row["kind"] == "creator" else FLIPNOTE
        if row["collection"] in taken and rule.fullmatch(row["target"]) and row["target"] not in removed:
            insert_new(db, "collected", {**row, "added_at": row["added_at"] if parse_time(row.get("added_at")) else now()})
    return new


def insert_new(db: sqlite3.Connection, table: str, row: dict) -> None:
    db.execute(f"INSERT OR IGNORE INTO {table}({', '.join(row)}) VALUES({', '.join('?' * len(row))})", list(row.values()))


def clean_look(value) -> str:
    """The saved list of a page type's styles, reduced to what this program itself would write ('' if it is not one)."""
    try:
        look = json.loads(value)
        parts = []
        for part in look["parts"]:
            if re.fullmatch(r"/files/site(?:/[0-9A-Za-z_@+%-][0-9A-Za-z._@+%-]*)+\.css", str(part.get("css") or "")):
                parts.append({"css": part["css"]})
            elif isinstance(part.get("style"), str) and "</" not in part["style"]:
                parts.append({"style": part["style"]})
        return json.dumps({"parts": parts, "body": re.sub(r"[^\w -]", "", str(look.get("body") or ""))}, ensure_ascii=False)
    except (ValueError, TypeError, KeyError, AttributeError):
        return ""


_PACKED = {".mp4", ".png", ".gif", ".jpg", ".jpeg", ".webp", ".woff", ".woff2", ".whl", ".zip"}  # these do not get any smaller


def pack_name(library: Library, text: str) -> Path:
    """A free name for a .zip of a part of the library, in letters that every system can unpack."""
    plain = unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode()
    plain = re.sub(r"[^A-Za-z0-9 _-]+", " ", plain)
    plain = " ".join(plain.split())[:30].strip() or "Flipnotes"
    taken = {str(job["target"]).lower() for job in library.jobs("kind='export' AND state NOT IN ('done', 'failed')")}
    number_, stem = 1, f"{FOLDER_NAME} - {plain} {datetime.now():%Y-%m-%d}"
    while True:
        path = library.folder / "exports" / f"{stem}{f' ({number_})' if number_ > 1 else ''}.zip"
        if not path.exists() and str(path).lower() not in taken:
            return path
        number_ += 1


def keep_only(db: sqlite3.Connection, things: list) -> str:
    """Leave only these creators, Flipnotes and groups in this copy of a library, with what their pages show.
    Returns the page to begin with, when there is one."""
    chosen = {kind: {str(target) for of, target in things if of == kind} for kind in ("creator", "flipnote", "group")}
    groups = {row[0] for row in db.execute("SELECT id FROM collections WHERE gone=0")} & chosen["group"]
    whole, single = set(chosen["creator"]), set(chosen["flipnote"])
    for group, kind, target in db.execute("SELECT collection, kind, target FROM collected"):
        if group in groups:
            (whole if kind == "creator" else single).add(target)
    whole &= {row[0] for row in db.execute("SELECT fsid FROM creators")}

    def only(name: str, values) -> None:
        db.execute(f"CREATE TEMP TABLE {name}(x TEXT PRIMARY KEY)")
        db.executemany(f"INSERT OR IGNORE INTO {name} VALUES(?)", ((str(value),) for value in values if value))

    only("whole", whole)
    only("single", single)
    db.execute("DELETE FROM flipnotes WHERE COALESCE(fsid, '') NOT IN (SELECT x FROM whole) AND id NOT IN (SELECT x FROM single)")
    kept = {row[0] for row in db.execute("SELECT id FROM flipnotes")}
    if not kept and not whole:
        raise Problem("What you chose is not in this library any more, so there is nothing to pack.")
    db.execute("DELETE FROM creators WHERE fsid NOT IN (SELECT x FROM whole)")
    db.execute("DELETE FROM creator_history WHERE fsid NOT IN (SELECT x FROM whole)")
    db.execute("DELETE FROM flipnote_history WHERE id NOT IN (SELECT id FROM flipnotes)")
    db.execute("DELETE FROM comments WHERE COALESCE(flipnote, '') NOT IN (SELECT id FROM flipnotes)")
    db.execute("DELETE FROM givers WHERE target NOT IN (SELECT id FROM flipnotes UNION ALL SELECT 'c' || id FROM comments)")
    db.execute("DELETE FROM songs WHERE id NOT IN (SELECT song FROM flipnotes WHERE song IS NOT NULL)")
    db.execute("DELETE FROM channels WHERE id NOT IN (SELECT channel FROM flipnotes WHERE channel IS NOT NULL)")
    # How far this library got with a channel or a long comment list says nothing about the copy: there, nothing starts by itself.
    db.execute("UPDATE channels SET read_order=NULL, read_page=NULL, read_at=NULL")
    db.execute("UPDATE flipnotes SET comment_page=-ABS(COALESCE(comment_page, 0)), star_page=-ABS(COALESCE(star_page, 0))")

    creators = [{"data": row[0]} for row in db.execute("SELECT data FROM creators")]
    shown = [loads(row["data"], {}) for row in creators]
    only("listed", [entry.get("id") for part in shown for entry in part.get("playlists") or []]
         + [entry.get("id") for part in shown for shelf in part.get("shelves") or [] for entry in shelf.get("playlists") or []])
    db.execute("DELETE FROM playlists WHERE COALESCE(fsid, '') NOT IN (SELECT x FROM whole) AND id NOT IN (SELECT x FROM listed)")

    parents = dict(db.execute("SELECT id, parent FROM family"))
    children: dict[str, list[str]] = {}
    for flipnote, parent in parents.items():
        children.setdefault(parent, []).append(flipnote)
    relatives, todo = set(), list(kept)
    while todo:
        flipnote = todo.pop()
        if flipnote and flipnote in parents and flipnote not in relatives:
            relatives.add(flipnote)
            todo += [parents[flipnote], *children.get(flipnote, ())]
    only("relatives", relatives)
    db.execute("DELETE FROM family WHERE id NOT IN (SELECT x FROM relatives)")

    db.execute("DELETE FROM news")
    only("packed", groups)
    db.execute("DELETE FROM collections WHERE id NOT IN (SELECT x FROM packed)")
    db.execute("DELETE FROM collected WHERE collection NOT IN (SELECT x FROM packed)")
    friends, _thumbs = only_in_lists(creators, [{"items": row[0]} for row in db.execute("SELECT items FROM playlists")], [])
    only("friends", [fsid for fsid, _picture in friends])
    db.execute("DELETE FROM people WHERE fsid NOT IN (SELECT x FROM friends UNION SELECT fsid FROM creators UNION SELECT COALESCE(fsid, '') FROM flipnotes "
               "UNION SELECT COALESCE(fsid, '') FROM comments UNION SELECT fsid FROM givers UNION SELECT COALESCE(fsid, '') FROM family UNION SELECT COALESCE(fsid, '') FROM playlists)")
    db.execute("DELETE FROM meta WHERE key != 'categories' AND key NOT LIKE 'look:%'")

    begin = ""
    if len(things) == 1:
        kind, target = things[0]
        begin = {"creator": f"/user/{target}@DSi", "flipnote": f"/watch/{target}", "group": f"/groups/{target}"}.get(kind, "")
        db.execute("INSERT INTO meta VALUES('opens', ?)", (begin,))
    return begin


def files_shown(library: Library, db: sqlite3.Connection) -> list[Path]:
    """The files that the pages of this (smaller) copy of the library show."""
    def rows(table: str, columns: str) -> list[dict]:
        names = [name.strip() for name in columns.split(",")]
        return [dict(zip(names, row)) for row in db.execute(f"SELECT {columns} FROM {table}")]
    flipnotes, creators = rows("flipnotes", "fsid, id"), rows("creators", "fsid, avatar, data")
    friends, listed = only_in_lists(creators, rows("playlists", "items"), [])
    pictures = friends | {(row["fsid"], row["avatar"]) for table in ("people", "creators", "comments") for row in rows(table, "fsid, avatar")}
    listed |= {(row["fsid"], row["id"]) for row in rows("family", "fsid, id")}
    files = [library.file(kind, row["fsid"], row["id"]) for row in flipnotes for kind in ("mp4", "ppm", "thumb") if row["fsid"]]
    files += [library.file("thumb", fsid, flipnote) for fsid, flipnote in listed if fsid and flipnote]
    files += [library.file("avatar", fsid, key) for fsid, key in pictures if fsid and key]
    files += [library.file("portrait", row["fsid"], row["avatar"]) for row in creators if row["avatar"]]
    files += [library.comment_file(row[0]) for row in db.execute("SELECT id FROM comments WHERE drawn=1")]
    files += [library.channel_file(row[0]) for row in db.execute("SELECT id FROM channels")]
    return sorted(set(files))


def export_library(library: Library, destination: Path, report=lambda **_: None, empty: bool = False, only: list | None = None) -> str:
    """One .zip of the whole library, to open or to merge elsewhere; with ``empty``, only the program and Sudomemo's look;
    with ``only`` (kind, id), just those creators, Flipnotes and groups."""
    destination = Path(destination).expanduser()
    if not destination.is_absolute():
        destination = library.folder / "exports" / destination
    destination.parent.mkdir(parents=True, exist_ok=True)
    report(message="Listing files")
    program = library.folder / "program"
    top = FOLDER_NAME if empty else destination.stem  # another name, so that it does not get unpacked over someone's own library
    scratch = Path(tempfile.mkdtemp(prefix="offline_sudomemo_"))
    partial = destination.with_name(destination.name + ".part")
    try:
        with library.reading() as db:  # before the files: archiving may go on meanwhile, and it saves files first
            copy = sqlite3.connect(scratch / DB_NAME)
            db.backup(copy)
        try:
            tables = [row[0] for row in copy.execute("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'")]
            if only:
                report(message="Choosing what goes along")
                keep_only(copy, only)
                shown = files_shown(library, copy)
            for table in tables if empty else ("queue", "removed", "unavailable"):
                copy.execute(f"DELETE FROM {table}" + (" WHERE key != 'categories' AND key NOT LIKE 'look:%'" if table == "meta" else ""))
            copy.execute("DELETE FROM meta WHERE key='added_packages'")
            copy.commit()
            copy.executescript("PRAGMA journal_mode=DELETE; VACUUM;")
        finally:
            copy.close()
        # The parts for Windows go along, so that the copy starts without the internet there. Macs block programs that
        # come out of a .zip, so on those, as on Linux, the starter gets its own.
        ready = {folder for folder in (program / "runtime").glob("windows-*") if (folder / "ready.txt").is_file()} if not empty else set()
        files = [library.folder / name for name in (*STARTERS, README_NAME)]
        files += [path for path in every_file(program) if program / "runtime" not in path.parents or ready & set(path.parents)]
        files += every_file(library.files / "site" if empty or only else library.files) + (shown if only else [])
        files = [path for path in files if path.is_file()]
        needed, free = sum(path.stat().st_size for path in files), shutil.disk_usage(destination.parent).free
        if needed + 200 * 1024 * 1024 > free:
            raise Problem(f"The .zip needs about {needed / 1e9:.1f} GB, but only {free / 1e9:.1f} GB is free there.")
        with zipfile.ZipFile(partial, "w", zipfile.ZIP_DEFLATED, allowZip64=True) as package:
            package.write(scratch / DB_NAME, f"{top}/{DB_NAME}")
            for position, path in enumerate(files, 1):
                try:
                    info = zipfile.ZipInfo.from_file(path, f"{top}/{path.relative_to(library.folder).as_posix()}", strict_timestamps=False)
                    source = open(path, "rb")
                except FileNotFoundError:  # removed by the user since
                    continue
                info.compress_type = zipfile.ZIP_STORED if path.suffix.lower() in _PACKED else zipfile.ZIP_DEFLATED
                if path.suffix in (".command", ".sh"):  # may be started, wherever this is unpacked
                    info.create_system, info.external_attr = 3, 0o100755 << 16
                with source, package.open(info, "w") as target:
                    shutil.copyfileobj(source, target, 1024 * 1024)
                if position % 25 == 0 or position == len(files):
                    report(done=position, total=len(files), message="Packing files")
        replace_file(partial, destination)
    finally:
        remove_quietly(partial)
        shutil.rmtree(scratch, ignore_errors=True)
    return f"Saved {destination} ({max(1, round(destination.stat().st_size / 1e6)):,} MB)."


def every_file(folder: Path) -> list[Path]:
    return [path for path in sorted(folder.rglob("*")) if path.is_file() and path.suffix != ".part" and "__pycache__" not in path.parts]


# ------------------------------------------------------------- background work

class Lane(threading.Thread):
    """Does one waiting job after another. There are two of these: one for what reads from Sudomemo, so that it is asked
    for one thing at a time, and one for what stays on this computer, which need not wait for the other."""

    def __init__(self, worker: "Worker", network: bool):
        super().__init__(daemon=True, name="network" if network else "local")
        self.worker, self.network = worker, network
        self.brake, self.wake, self.live = Brake(), threading.Event(), {}

    def run(self) -> None:
        while not self.worker.closing.is_set():
            try:
                job = self.worker.library.next_job(NETWORK, but=not self.network)
                if job is None and self.network and self.worker.unanswered():
                    continue
                if job is None:
                    self.wake.wait(3)
                    self.wake.clear()
                else:
                    self.worker.process(job)
            except (OSError, sqlite3.Error) as exc:  # the library cannot be written to right now
                say(f"[!] {type(exc).__name__}: {exc}")
                self.live = {}
                self.wake.wait(30)


PARKED, YIELDED = "Paused by you", "Something else goes first"  # why one job stops while the others go on


class Worker:
    """Does the waiting jobs in the background while the pages stay usable."""

    def __init__(self, library: Library, chatty: bool = False):
        self.library, self.chatty = library, chatty
        self.closing = threading.Event()
        self.lanes = (Lane(self, True), Lane(self, False))
        self.net: Client | None = None
        self.refusals: dict[int, int] = {}
        library.unanswered()  # nobody answered the last time, so those lists wait with the others now
        with library.writing() as db:  # nothing is requested before someone presses Continue
            db.execute("UPDATE queue SET state='paused', message='Not finished yet.' WHERE state IN ('running', 'waiting')")
            if not db.execute("SELECT 1 FROM meta WHERE key='comments_asked'").fetchone():  # version 1.4 just went on with the big ones
                for (flipnote,) in db.execute("SELECT id FROM flipnotes WHERE comment_page>0 OR star_page>0").fetchall():
                    library._settle(db, flipnote, 0)
                db.execute("INSERT INTO meta(key, value) VALUES('comments_asked', ?)", (now(),))

    def start(self) -> None:
        for lane in self.lanes:
            lane.start()

    def wake(self) -> None:
        for lane in self.lanes:
            lane.wake.set()

    def running(self) -> list[dict]:
        """What is being done right now, the job that reads from Sudomemo first."""
        return [dict(lane.live) for lane in self.lanes if lane.live]

    def unanswered(self) -> bool:
        """Everything else is done: big comment lists nobody said anything about are read now. Not while it is paused."""
        return not self.library.jobs("state='paused' AND COALESCE(parked, 0)=0") and self.library.unanswered(ANSWER_TIME)

    def resting(self) -> tuple[float, str] | None:
        """(when it goes on, why) while everything waits because Sudomemo asked for a break or cannot be reached."""
        return self.net.resting() if self.net and self.lanes[0].live else None

    def process(self, job: dict) -> str:
        """Do a job, or the next part of one. Returns its state afterwards."""
        network = job["kind"] in NETWORK
        lane = self.lanes[0 if network else 1]
        lane.brake.release()
        if self.closing.is_set():
            lane.brake.pull("The program was closed")
        if not self.library.jobs("id=?", job["id"]):  # cancelled just now
            return "cancelled"
        started = time.monotonic()
        log(f"Started: {job['kind']} {job['target']} {job['mode'] or ''}")
        live = lane.live = {"id": job["id"], "kind": job["kind"], "target": job["target"], "done": 0, "total": 0,
                            "message": "Starting", "since": started, "at": started, "base": 0}
        saved = 0.0

        def report(done=None, total=None, message=None, about=None) -> None:
            nonlocal saved
            if lane.brake.event.is_set():
                raise Paused(lane.brake.reason)
            moment = time.monotonic()
            if total is not None and total != live["total"]:
                live.update(total=total, since=moment, at=moment, base=done or 0)
            if done is not None:
                if done > live["done"]:
                    if moment - live["at"] > 60:  # a break says nothing about how long the rest will take
                        live["since"] += moment - live["at"]
                    live["at"] = moment
                live["done"] = done
            if about is not None:
                live["about"] = about  # the Flipnote whose comments are being read
            if message is not None:
                live["message"] = message
                if self.chatty:
                    print(f"    {'[' + str(live['done']) + '/' + str(live['total']) + '] ' if live['total'] else ''}{message}")
            if moment - saved > 1:
                saved = moment
                self.library.set_job(job["id"], done=live["done"], total=live["total"], message=live["message"])

        turn = {}
        try:
            summary, state = self._do(job, lane.brake, report), "done"
        except Later as exc:
            summary, state, turn = str(exc), "waiting", {"turn": (job["turn"] or 0) + 1}
            self.refusals.pop(job["id"], None)
        except Asking:
            summary, state = "", "asking"
        except Paused as exc:
            summary, state = f"{str(exc).rstrip('.')}. Everything saved so far is kept.", "paused"
        except Refused as exc:  # perhaps only this one; the others get their turn first
            self.refusals[job["id"]] = self.refusals.get(job["id"], 0) + 1
            summary, state = str(exc), "waiting" if self.refusals[job["id"]] < 3 else "failed"
            turn = {"turn": (job["turn"] or 0) + 1, "place": max((other["place"] or 0 for other in self.library.jobs("state IN ('running', 'waiting')")), default=0)}
        except Problem as exc:
            summary, state = str(exc), "failed"
        except Exception as exc:  # keep the program running whatever one job does
            import traceback
            say(traceback.format_exc())
            summary, state = f"Unexpected problem: {type(exc).__name__}: {exc}", "failed"
        alone = lane.brake.reason if lane.brake.event.is_set() and lane.brake.reason in (PARKED, YIELDED) else ""
        if state in ("waiting", "paused") and alone:
            state, summary = ("waiting", f"{alone}.") if alone == YIELDED else ("paused", f"{alone}. Everything saved so far is kept.")
        elif state == "waiting" and lane.brake.event.is_set():  # everything was paused just when a part was finished
            state = "paused"
        self.library.set_job(job["id"], state=state, message=summary, done=live["done"], total=live["total"], **turn)
        if not self.library.jobs("id=?", job["id"]):  # cancelled: nothing follows, and what was added since is not held up
            if network:
                self.library.want_long_lists(False)
                with self.library.writing() as db:  # what was on its way may have brought up a question
                    db.execute("DELETE FROM queue WHERE kind='comments' AND state='asking'")
            self.discard(job["target"])
            lane.live = {}
            say("[i] Cancelled. Everything saved so far is kept.")
            return "cancelled"
        if network and state == "done" and job["kind"] != "comments" and self.library.long_lists():
            self.library.follow("comments", "")
        if network and not alone and (state == "paused" or lane.brake.event.is_set()):  # what stopped this one would stop the others too
            self.hold()
        if state in ("done", "failed"):
            self.discard(job["target"])
        lane.live = {}
        if summary:
            say(f"[{'+' if state in ('done', 'waiting') else '!'}] {summary}")
        return state

    def _do(self, job: dict, brake: Brake, report) -> str:
        if job["kind"] in NETWORK:
            fetch_parts(self.library)
            certificates = part_file(self.library, CERTIFICATES)
            if self.net is None or (certificates and not self.net.certificates):
                self.net = Client(brake, certificates)
            archiver, finished = Archiver(self.library, self.net, report, job), False
            try:
                summary, finished = archiver.run(), True
                return summary
            except (Later, Asking):
                finished = True
                raise
            finally:
                archiver.close(finished)
        if job["kind"] == "s2r":
            summary = add_originals(self.library, Path(job["target"]), report)
            marks = json.loads(self.library.meta("added_packages", "[]")) + [package_mark(Path(job["target"]))]
            self.library.set_meta(added_packages=json.dumps(marks[-200:]))
            fetch_parts(self.library)
            return summary
        if job["kind"] == "merge":
            return merge_library(self.library, Path(job["target"]), report)
        if job["kind"] == "export":
            only = loads(job["mode"], []) if (job["mode"] or "").startswith("[") else None
            return export_library(self.library, Path(job["target"]), report, empty=job["mode"] == "empty", only=only)
        raise Problem(f"Unknown job {job['kind']}")

    @staticmethod
    def time_left(live: dict) -> str:
        """'about 12 minutes left', once enough was done to tell."""
        finished = live["done"] - live["base"]
        if finished < 3 or live["total"] <= live["done"]:
            return ""
        return f"about {duration((time.monotonic() - live['since']) / finished * (live['total'] - live['done']))} left"

    def dismiss(self, job: int) -> None:
        """Take a job that is not running off the list."""
        with self.library.writing() as db:
            row = db.execute("SELECT kind, target FROM queue WHERE id=? AND state!='running'", (job,)).fetchone()
            db.execute("DELETE FROM queue WHERE id=? AND state!='running'", (job,))
        if row and row["kind"] == "comments":
            if not row["target"]:  # otherwise it was only the question, and nothing was being read
                self.library.want_long_lists(False)
        elif row:
            self.discard(row["target"])

    def discard(self, target: str) -> None:
        """Delete the copy of a file that was dropped on the page, once it is no longer needed."""
        path = Path(target)
        if path.parent.parent == self.library.folder / "incoming":
            shutil.rmtree(path.parent, ignore_errors=True)

    def hold(self) -> None:
        """Nothing more is read from Sudomemo until someone presses Continue."""
        with self.library.writing() as db:
            db.execute(f"UPDATE queue SET state='paused', message='Paused.' WHERE state='waiting' "
                       f"AND kind IN ({', '.join('?' * len(NETWORK))})", NETWORK)

    def stop(self) -> None:
        """Pause everything."""
        with self.library.writing() as db:
            db.execute("UPDATE queue SET state='paused', message='Paused.' WHERE state='waiting'")
        for lane in self.lanes:
            if lane.live:
                lane.brake.insist("Stopped by you")
                if lane.network:
                    self.hold()

    def pause(self, job: int) -> None:
        """Pause one job; the others go on."""
        with self.library.writing() as db:  # noted first: if it is just between two parts, it does not start the next one
            db.execute("UPDATE queue SET parked=1 WHERE id=? AND state IN ('running', 'waiting', 'paused')", (job,))
            db.execute("UPDATE queue SET state='paused', message=? WHERE id=? AND state IN ('waiting', 'paused')", (f"{PARKED}.", job))
        for lane in self.lanes:
            if lane.live.get("id") == job:
                lane.brake.insist(PARKED)

    def resume(self, job: int = 0) -> None:
        """Go on with one job, or with all that were not paused one by one."""
        with self.library.writing() as db:
            db.execute("UPDATE queue SET state='waiting', message='', parked=0 WHERE state='paused' AND " + ("id=?" if job else "COALESCE(parked, 0)=0"),
                       (job,) if job else ())
        self.keep_order()
        self.wake()

    def move(self, job: int, step: str, beside: int = 0) -> None:
        self.library.move_job(job, step, beside)
        self.keep_order()
        self.wake()

    def keep_order(self) -> None:
        """When a job was put before the one that is reading from Sudomemo, that one makes way at once and goes on later.
        Work on this computer is not interrupted: a merge would have to start again."""
        lane = self.lanes[0]
        mine = self.library.jobs("id=? AND state='running'", lane.live.get("id"))
        if mine and self.library.jobs(f"state='waiting' AND place<? AND kind IN ({', '.join('?' * len(NETWORK))})", mine[0]["place"] or 0, *NETWORK):
            lane.brake.pull(YIELDED)

    def cancel(self) -> int:
        """Stop everything at once and forget what was still to be done. Returns how many jobs that were."""
        jobs = self.library.cancel()  # first, so that a job that is just starting finds out as well
        for lane in self.lanes:
            lane.brake.insist("Cancelled by you")
            lane.live = {}
        for job in jobs:
            if job["state"] != "running":
                self.discard(job["target"])
        log(f"Cancelled everything: {len(jobs)}")
        return len(jobs)

    def close(self, seconds: float = 20) -> None:
        self.closing.set()
        for lane in self.lanes:
            lane.brake.insist("The program was closed")
            lane.wake.set()
        for lane in self.lanes:
            if lane.is_alive():
                lane.join(seconds)


def duration(seconds: float) -> str:
    """'a minute', '12 minutes', '6 hours' or '3 days'."""
    for size, word in ((86400, "day"), (3600, "hour"), (60, "minute")):
        if seconds >= size * (2 if word != "minute" else 1):
            return plural(round(seconds / size), word)
    return "a minute"


# --------------------------------------------------------- the library folder

FOLDER_NAME, README_NAME = "Offline Sudomemo", "READ ME FIRST.txt"
_BAT = r"""@echo off
rem  Starts Offline Sudomemo. The first start downloads what is missing into the folder "program".
rem  Nothing is installed on this computer: delete this whole folder and everything is gone.
setlocal EnableExtensions DisableDelayedExpansion
title Offline Sudomemo
set "OFFLINE_SUDOMEMO_STARTER=1"
set "TOOLS=%SystemRoot%\System32"

pushd "%~dp0program" 2>nul || goto packed
if not exist "offline_sudomemo.py" goto packed

set "CPU=%PROCESSOR_ARCHITECTURE%"
if defined PROCESSOR_ARCHITEW6432 set "CPU=%PROCESSOR_ARCHITEW6432%"
set "KIND="
if /i "%CPU%"=="AMD64" set "KIND=amd64" & set "SHA256=52b9775fe08eb7344068fb2ea161482cd78fdccbbe921603271cd60aaaec5964"
if /i "%CPU%"=="ARM64" set "KIND=arm64" & set "SHA256=e3468b4af2bec7dd6390a271f347213b1a18658b0bf33a9d2b73554a2fba536e"
if /i "%CPU%"=="x86" set "KIND=win32" & set "SHA256=f1543601436a99754e06c366269424551fe78fd204a17d08b159ff6e64ac0128"
set "OWN=runtime\windows-%KIND%"
set "PYTHON=%OWN%\python.exe"
set "TRIED="
if exist "%OWN%\ready.txt" if exist "%PYTHON%" goto start

echo.
echo   Welcome to Offline Sudomemo!
echo.
echo   This is the first start on this computer, so the parts it needs are downloaded now
echo   (about 13 MB). That happens only once. Everything stays inside this folder, and
echo   nothing is installed on your computer.
echo.
md runtime 2>nul
2>nul (copy /y nul "runtime\test-%RANDOM%.tmp" >nul) || goto readonly
del /q "runtime\test-*.tmp" 2>nul

:setup
if exist "%OWN%\ready.txt" if exist "%PYTHON%" goto start
if defined TRIED goto installed
2>nul (9>>"runtime\setup.lock" ver >nul) || (
  echo   Another window is already doing this. Waiting for it...
  "%TOOLS%\ping.exe" -n 4 127.0.0.1 >nul
  goto setup
)
9>>"runtime\setup.lock" call :install
goto setup

:install
set "TRIED=1"
if not defined KIND exit /b 1
set "FILE=runtime\python-%KIND%.zip"
call :good && goto unpack
if not exist "%TOOLS%\curl.exe" exit /b 1
echo   Downloading Python, the language this program is written in, from python.org:
for %%O in ("" "--ssl-no-revoke") do (
  "%TOOLS%\curl.exe" %%~O -f -L --proto =https --retry 3 --connect-timeout 20 -# -o "%FILE%.part" "https://www.python.org/ftp/python/3.14.11/python-3.14.11-embed-%KIND%.zip" && move /y "%FILE%.part" "%FILE%" >nul
  call :good && goto unpack
)
exit /b 1

:unpack
echo   Unpacking it...
md "%OWN%" 2>nul
"%TOOLS%\tar.exe" -xf "%FILE%" -C "%OWN%" || exit /b 1
"%PYTHON%" -c "import ssl, sqlite3" || exit /b 1
del /q "%FILE%"
>"%OWN%\ready.txt" echo Python 3.14.11 from python.org, only for Offline Sudomemo.
exit /b 0

:good
rem  The download is used only if it is exactly the file that python.org published.
set "GOT="
if exist "%FILE%" for /f "skip=1 delims=" %%H in ('%TOOLS%\certutil.exe -hashfile "%FILE%" SHA256') do if not defined GOT set "GOT=%%H"
if defined GOT set "GOT=%GOT: =%"
if /i "%GOT%"=="%SHA256%" exit /b 0
if exist "%FILE%" del /q "%FILE%"
exit /b 1

:installed
rem  That did not work, but a Python that is already installed will do, if it is new enough.
for %%P in ("py -3" "python") do (
  %%~P -c "import sys, ssl, sqlite3; sys.exit(sys.version_info < (3, 9))" >nul 2>nul && set "PYTHON=%%~P" && goto start
)
echo.
echo   The parts it needs could not be downloaded.
echo   Please check that this computer is online, then double-click the start file again.
goto problem

:start
%PYTHON% offline_sudomemo.py %* && (popd & exit /b 0)
goto problem

:packed
echo.
echo   Offline Sudomemo is still packed in its .zip file.
echo   Close this window, right-click the .zip file and choose "Extract All...".
echo   Then double-click the start file in the folder that opens.
goto problem

:readonly
echo.
echo   Windows does not allow changes in this folder. Move the whole Offline Sudomemo folder
echo   somewhere else, for example to your Documents, and start it from there.

:problem
echo.
pause
exit /b 1
"""
_SH = r"""#!/bin/sh
# Starts Offline Sudomemo. If this computer has no suitable Python, the first start downloads one into the folder
# "program". Nothing is installed on this computer: delete this whole folder and everything is gone.
# If a double-click does not work: open a terminal, type  sh  and a space, drag this file into it and press Return.

stop() {
  printf '\n  %s\n\n  Press Return to close. ' "$1"
  read -r _
  exit 1
}

cd "$(dirname "$0")/program" 2>/dev/null && [ -f offline_sudomemo.py ] ||
  stop 'Please unpack the whole .zip first, then start Offline Sudomemo from the unpacked folder.'

fits() { "$1" -c 'import sys, ssl, sqlite3; sys.exit(sys.version_info < (3, 9))' >/dev/null 2>&1; }

system=$(uname -s)
case "$system $(uname -m)" in
  'Darwin arm64') kind=aarch64-apple-darwin sum=31560ea435133f1f81691492e56a84471e618ce242a835eb87e24c79c57c993c ;;
  'Darwin x86_64') kind=x86_64-apple-darwin sum=9e108fdb39f20ebcd1e618c3ece8d34e9b98731429e5f81729c867e94604b191 ;;
  'Linux aarch64') kind=aarch64-unknown-linux-gnu sum=0d5e1d3b73331d78d11d2d8653f20fb6efb1ac2fac62845cd7fdd87dc2da2758 ;;
  'Linux x86_64') kind=x86_64-unknown-linux-gnu sum=af8720bd1e0d71d84f3da6cbf0d8ac93fc1bc381e868f173c880a3f134bd0b19 ;;
  *) kind=other sum= ;;
esac
own="runtime/$kind/python/bin/python3" python=
[ -f "runtime/$kind/ready.txt" ] && fits "$own" && python=$own
for candidate in python3 python; do
  [ -n "$python" ] && break
  # Without Apple's developer tools, a Mac's own python3 does nothing but ask to install them.
  [ "$system $(command -v "$candidate")" = 'Darwin /usr/bin/python3' ] && ! xcode-select -p >/dev/null 2>&1 && continue
  fits "$candidate" && python=$candidate
done

if [ -z "$python" ] && [ -n "$sum" ]; then
  printf '\n  Welcome to Offline Sudomemo!\n\n  This is the first start on this computer, so the parts it needs are downloaded now.\n'
  printf '  That happens only once. Everything stays inside this folder, and nothing is installed.\n\n'
  work="runtime/setup-$$"
  mkdir -p "$work" 2>/dev/null ||
    stop 'This folder cannot be changed. Move the whole Offline Sudomemo folder somewhere else and start it from there.'
  file="$work/python.tar.gz"
  address="https://github.com/astral-sh/python-build-standalone/releases/download/20261215/cpython-3.14.11%2B20261215-$kind-install_only_stripped.tar.gz"
  if command -v curl >/dev/null 2>&1; then
    curl -f -L --retry 3 --connect-timeout 20 -# -o "$file" "$address"
  else
    wget -O "$file" "$address"
  fi
  # The download is used only if it is exactly the file that was published.
  if command -v sha256sum >/dev/null 2>&1; then got=$(sha256sum "$file" 2>/dev/null)
  else got=$(shasum -a 256 "$file" 2>/dev/null); fi
  if [ "${got%% *}" = "$sum" ] && tar -xzf "$file" -C "$work" && fits "$work/python/bin/python3"; then
    rm "$file"
    echo 'Python 3.14.11 from python-build-standalone, only for Offline Sudomemo.' >"$work/ready.txt"
    [ -f "runtime/$kind/ready.txt" ] || { rm -rf "runtime/$kind"; mv "$work" "runtime/$kind"; }
    python=$own
  fi
  rm -rf "$work"
fi
[ -n "$python" ] ||
  stop 'The parts it needs could not be downloaded. Please check that this computer is online, then start it again.'

OFFLINE_SUDOMEMO_STARTER=1 "$python" offline_sudomemo.py "$@" || stop 'Offline Sudomemo stopped because of the problem above.'
"""
_README = """OFFLINE SUDOMEMO

Saved copies of Sudomemo pages that you can browse on your own computer, even without the
internet: Flipnotes, stars, comments, channels and profiles. You can save more creators
yourself, and merge your collection with other people's.


HOW TO START

Windows 10 or 11
  1. Is this folder still inside a .zip file? Then right-click the .zip, choose
     "Extract All...", and open the folder that appears.
  2. Double-click "Start Offline Sudomemo (Windows)".
  3. If Windows shows a warning because the file came from the internet, click "Run".
     If it says "Windows protected your PC", click "More info", then "Run anyway".

Mac
  1. Double-click "Start Offline Sudomemo (Mac)".
  2. If your Mac does not want to open it: open System Settings > Privacy & Security,
     scroll down and click "Open Anyway". On an older Mac, right-click the file and
     choose Open.

Linux
  Right-click "Start Offline Sudomemo (Linux)" and choose "Run as a Program".

If that does not work on a Mac or on Linux: open a terminal, type  sh  and a space, drag
the start file into the window, and press Return.

The first start needs the internet, because it downloads the parts that are missing
(about 13 MB on Windows). After that it also works offline. Everything stays inside this
folder and nothing is installed on your computer.

Your web browser then opens with the pages. Keep the small black window open while you
use them, and close it when you are done.


WHAT YOU CAN DO

Everything is under "My library", at the top of every page.

  Add someone's library
    Did someone send you their Offline Sudomemo .zip? Leave it in your Downloads folder:
    "My library" finds it and shows a Merge button. You can also drop the .zip on the page.
    Do not copy it over this folder, because that would replace your own library.

  Save a creator
    Paste the address of their profile page on sudomemo.net. Do it again later to update
    them; the older numbers are kept, so you can compare.

  Send your library to someone
    "Make a .zip of everything" packs it into one file. "Make an empty copy" packs only
    the program, for someone who wants to start their own.

  Save the news, or a whole category of channels
    "My library" has buttons for Sudomemo's news, every article since 2014, and for all
    Weekly Topics there ever were. The other categories have one on their own page.

  Long comment lists
    The first 50 or so comments are saved with every Flipnote. When there are more than 200
    others, "My library" asks whether you want them, because that can take hours. Everything
    else goes on meanwhile, and if you do not answer, they are read last of all. If you say
    no, the page of the Flipnote has a Resume button, and a Pause button while they are read.

  Choose what is saved with it
    When you add or update something, tick what you want for all of it: comments, playlists
    and shelves, and genealogies, which are the originals and all spin-offs of its Flipnotes.
    A genealogy can be huge, so you are asked first when it has more than 100 Flipnotes.

  Send one creator or one Flipnote
    Press "Export" on the page of a creator, a Flipnote or a group, or press "Choose several"
    above a list. You get one .zip with just that and this program, in the folder "exports".
    Whoever gets it can start it like this one, or merge it into their own library.

  Put things in groups
    "Groups", at the top, are your own collections of creators and single Flipnotes, for
    example "Friends" or "Music videos". A group's page shows all their Flipnotes together.
    Add someone on their page, or press "Choose several" above any list. Groups are part of
    your library, so they go along when you send it to someone.

  Choose what is saved first
    Everything you add is listed under "Progress" in "My library". Drag a line to another
    place, or use its arrows; the first one is done first. Each line can also be paused on
    its own, and resumed later.

  Add your own original Flipnotes (.ppm)
    Only you can export them, with RexiMemo's Firefox add-on. "My library" explains how.


GOOD TO KNOW

  - Only start copies of this program that come from someone you trust. Merging is safe
    either way: it only reads what is in the other library and never starts its program.
  - Flipnotes, drawings and comments belong to the people who made them. If a creator asks
    not to be included, please remove them ("My library" has a button for that).
  - The program only reads pages that any visitor can see, slowly, and follows Sudomemo's
    robots.txt. It never asks for a password. Sudomemo's pages also carry a notice saying
    that automated tools are not authorized to access its content. Keep that in mind when
    you decide whether to save more creators.
  - This is an unofficial fan-made tool. Styles, icons and fonts belong to Sudomemo and its
    licensors.


WHAT IS IN THIS FOLDER

  library.sqlite3   all the information
  files             videos, original Flipnotes, pictures, and Sudomemo's look
  program           the program itself, written in Python, and the parts it downloaded
  exports           the .zip files you made, if any
"""
STARTERS = {"Start Offline Sudomemo (Windows).bat": _BAT.replace("\n", "\r\n"), "Start Offline Sudomemo (Mac).command": _SH,
            "Start Offline Sudomemo (Linux).sh": _SH}


def bundle(library: Library) -> None:
    """Keep this program, its start files and the README in the library's folder, so that the folder is all anyone needs."""
    own, copy = Path(__file__).resolve(), library.folder / "program" / "offline_sudomemo.py"
    try:
        if own != copy:
            theirs = copy.read_text(encoding="utf-8") if copy.is_file() else ""
            version = id_in(r'(?m)^VERSION = "([\d.]+)"', theirs) or "0"
            if [int(part) for part in version.split(".")] <= [int(part) for part in VERSION.split(".")]:
                write_text(copy, own.read_text(encoding="utf-8"))
        write_text(library.folder / README_NAME, _README.replace("\n", "\r\n"))
        for name, text in STARTERS.items():
            write_text(library.folder / name, text)
            os.chmod(library.folder / name, 0o755)
    except OSError as exc:
        print(f"[!] The start files could not be refreshed: {exc}")


def lock_library(library: Library):
    """Held while this program runs, so two copies never archive into one library. None = someone else has it."""
    handle = open(library.folder / "library.lock", "a+")
    try:
        if os.name == "nt":
            import msvcrt
            handle.seek(0)
            msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        return handle
    except OSError:
        handle.close()
        return None


# ------------------------------------------------------------------- pages
# Built with Sudomemo's own markup and class names, so its saved stylesheets give them its look.

SORTS = {
    "recent": ("New Arrivals", "f.uploaded DESC, f.id DESC"),
    "popular": ("Popular (stars)", "f.stars DESC, f.plays DESC, f.id"),
    "hot": ("Hot", "f.hot DESC, f.stars DESC, f.id"),
    "random": ("Random", ""),
    "featured": ("With badges", "f.uploaded DESC, f.id DESC"),
    "oldest": ("Oldest", "COALESCE(NULLIF(f.uploaded, ''), '9999'), f.id"),
    "plays": ("Most plays", "f.plays DESC, f.stars DESC, f.id"),
    "downloads": ("Most downloads", "f.downloads DESC, f.stars DESC, f.id"),
    "comments": ("Most comments", "f.comments DESC, f.stars DESC, f.id"),
    **{color: (f"Most {color} stars", f"f.{color} DESC, f.stars DESC, f.id") for color in STAR_COLORS},
    "rank": ("Creator rank", "COALESCE(c.rank, 999999999), f.stars DESC, f.id"),
    "longest": ("Longest", "COALESCE(f.frames, 0) / CASE f.speed WHEN 1 THEN .5 WHEN 2 THEN 1 WHEN 3 THEN 2 WHEN 4 THEN 4 "
                           "WHEN 5 THEN 6 WHEN 6 THEN 12 WHEN 7 THEN 20 ELSE 30 END DESC, f.id"),
    "title": ("Title A–Z", "f.fold, f.id"),
}
SORT_LOOK = {"hot": ("fas fa-fw fa-fire", "hot"), "popular": ("fas fa-fw fa-star", "popular"),
             "recent": ("fas fa-fw fa-clock", "recent"), "random": ("fas fa-fw fa-random", "random"),
             "featured": ("fas fa-fw fa-trophy", "trophies"), "rank": ("fas fa-fw fa-crown", "ranking")}
KINDS = {
    "": ("All Flipnotes", ""), "memo": ("With memo+", "f.memo_plus=1"), "spinoff": ("Spin-offs", "f.spinoff=1"),
    "original": ("Originals only", "COALESCE(f.spinoff, 0)=0"), "song": ("With a song", "COALESCE(f.song, '')!=''"),
    "ppm": ("With original .ppm", "f.ppm=1"), "noppm": ("Without .ppm", "COALESCE(f.ppm, 0)=0"),
    "gone": ("No longer on Sudomemo", "f.gone IS NOT NULL"),
    "theirs": ("By creators in this library", "f.fsid IN (SELECT fsid FROM creators)"),
    "loose": ("By others (playlists, shelves, channels)", "f.fsid NOT IN (SELECT fsid FROM creators)"),
}
CREATOR_SORTS = {
    "rank": ("Rank", "COALESCE(rank, 999999999), stars DESC"), "stars": ("Stars", "stars DESC"),
    "flipnotes": ("Flipnotes", "saved DESC"), "followers": ("Followers", "followers DESC"),
    "views": ("Views", "views DESC"), "name": ("Name", "fold"), "archived": ("Last archived", "archived_at DESC"),
}
PAGE_SIZE = 36
WHAT = {"flipnote": "Flipnote", "news": "news article", "section": "category", "family": "genealogy"}  # what jobs are about, where it is not their own name
BLANK = "data:image/gif;base64,R0lGODlhBAADAIEAAAAAAAAAAAAAAAAAACH5BAEAAAAALAAAAAAEAAMAAAgIAAEIHEhQYEAAOw=="  # shaped like a Flipnote


def loads(text, fallback):
    try:
        value = json.loads(text) if text else fallback
    except (ValueError, RecursionError):
        return fallback
    return value if isinstance(value, type(fallback)) else fallback


def icon(classes: str) -> str:
    return f'<i aria-hidden="true" class="{esc(classes)}"></i>' if classes else ""


def card(title: str, body: str, look: str = "", header: str = "", extra: str = "mb-sm-3", body_class: str = "py-2") -> str:
    return (f'<div class="card panel-common {extra}"><div class="card-header theme-panel-title {header}">'
            f'<span class="card-title">{icon(look)} {title}</span></div>'
            f'<div class="card-body theme-panel-body {body_class}">{body}</div></div>')


def star_spans(row, separator: str = "") -> str:
    """The coloured star counts, as on a profile."""
    return separator.join(f'<span class="star-span starcolor-{color}">★{count(row[color])} </span>'
                          for color in STAR_COLORS if row[color])


def change(new, old) -> str:
    if new is None or old is None or new == old:
        return ""
    up = new > old
    return f' <small class="os-{"up" if up else "down"}">{"+" if up else "−"}{abs(new - old):,}</small>'


def saved_here(amount: int) -> str:
    return f" ({count(amount)})" if amount else ""


def effort(flipnotes: int) -> str:
    """What it takes to save so many Flipnotes: 'about 6 minutes, 35 MB'."""
    size = flipnotes * 0.35
    return f"about {duration(flipnotes * 3.7)}, " + (f"{size / 1000:.1f} GB" if size >= 1000 else f"{max(1, round(size))} MB")


def reading_time(comments: int) -> str:
    """How long it takes to read so many comments: 10 on a page, and Sudomemo allows about 24 pages a minute."""
    return f"about {duration(max(60, comments * 0.27))}"


def like(word: str) -> str:
    """A search word for SQL's LIKE, with its wildcards made ordinary."""
    return "%" + re.sub(r"([\\%_])", r"\\\1", word) + "%"


class Page:
    """Builds one page. ``args`` are the address's ?name=value pairs."""

    def __init__(self, app, db: sqlite3.Connection, path: str, args: dict):
        self.app, self.library, self.db, self.path, self.args = app, app.library, db, path, args
        self.creators = {row[0] for row in db.execute("SELECT fsid FROM creators")}

    # pieces ------------------------------------------------------------

    def url(self, path: str = "", **changes) -> str:
        """This address with some parts changed; empty values are left out."""
        args = {**self.args, **{key: value for key, value in changes.items()}}
        if "page" not in changes:
            args.pop("page", None)
        query = urllib.parse.urlencode({key: value for key, value in args.items() if value not in ("", None)})
        return urllib.parse.quote(path or self.path, safe="/@") + (f"?{query}" if query else "")

    def link(self, href: str) -> tuple[str, bool]:
        """An address on Sudomemo -> this library's copy when it has one, otherwise the site itself."""
        full, external = web_link(href)
        if not full:
            return "", True
        parts = urllib.parse.urlsplit(full)
        if parts.netloc in HOSTS:
            fsid = fsid_in(parts.path) if parts.path.startswith("/user/") else ""
            if fsid:
                return (f"/user/{fsid}@DSi", False) if fsid in self.creators else (f"{ORIGIN}/user/{fsid}@DSi", True)
            article = news_id(parts.path)
            if article and self.db.execute("SELECT 1 FROM news WHERE id=?", (article,)).fetchone():
                return f"/news/{article}.htm", False
            for pattern, table in ((r"^/watch/([0-9A-Za-z_]+)/?$", "flipnotes"), (r"^/channel/(\d+)/?$", "channels"),
                                   (r"^/playlist/(\d+)/?$", "playlists"), (r"^/browse/song/(\d+)/?$", "songs")):
                found = id_in(pattern, parts.path)
                if found and self.db.execute(f"SELECT 1 FROM {table} WHERE id=?", (found.upper(),)).fetchone():
                    return parts.path.rstrip("/"), False
        elif parts.netloc == "flipnot.es" and parts.path.strip("/"):
            row = self.db.execute("SELECT id FROM flipnotes WHERE short_id=?", (parts.path.strip("/"),)).fetchone()
            if row:
                return f"/watch/{row[0]}", False
            if self.db.execute("SELECT 1 FROM news WHERE id=?", (parts.path.strip("/"),)).fetchone():
                return f"/news/{parts.path.strip('/')}.htm", False
        return full, external

    def anchor(self, href: str, body: str, classes: str = "theme-link", more: str = "", query: str = "") -> str:
        """A link to ``href``, or to the copy here with ``query`` added to its address."""
        target, external = self.link(href)
        target += "" if external else query
        extra = ' target="_blank" rel="noopener noreferrer"' if external else ""
        return f'<a class="{classes}" href="{esc(target)}"{extra}{more}>{body}</a>'

    def person(self, fsid: str, name: str, classes: str = "theme-link", body: str = "", add: bool = True, more: str = "") -> str:
        """A creator's name: their page here, or Sudomemo with a button to add them."""
        label = body or esc(name or fsid)
        if not FSID.fullmatch(fsid or ""):
            return label
        link = self.anchor(f"/user/{fsid}@DSi", label, classes, more)
        return link + (self.add_button(fsid, name) if add and fsid not in self.creators else "")

    @staticmethod
    def add_button(fsid: str, name: str = "", text: str = "") -> str:
        label = f"Archive {name or fsid}"
        return (f'<button type="submit" form="os-add" name="fsid" value="{esc(fsid)}" class="{"ugobtn" if text else "os-add"}" '
                f'title="{esc(label)}: add this creator to your library" aria-label="{esc(label)}">'
                f'<i aria-hidden="true" class="fas fa-fw fa-plus"></i>{" " + esc(text) if text else ""}</button>')

    CHOICES = {"flipnotes": "New Flipnotes, and ones with new stars", "again": "All their Flipnotes again, to see today's plays, stars and comments",
               "comments": "Comments", "lists": "Playlists and shelves, with their Flipnotes", "tree": "Genealogies: originals and all spin-offs"}

    def choices(self, names: tuple, chosen: str = "") -> str:
        """Boxes to tick: what a whole job saves."""
        ticked = set((chosen or self.library.usual()).split(","))
        return '<input type="hidden" name="picked" value="1">' + "".join(
            f'<label class="os-choice"><input type="checkbox" name="{"mode" if name == "again" else "want"}" value="{"full" if name == "again" else name}"'
            f'{" checked" if name in ticked else ""}> {esc(self.CHOICES[name])}</label>' for name in names)

    def picker(self, kind: str, target: str, text: str, look: str = "fas fa-fw fa-sync-alt", mode: str = "", following: str = "/library", action: str = "start", go: str = "Start") -> str:
        """A button that first shows what can be saved or updated, and then starts the job."""
        names = {"creator": ("flipnotes", "again", "comments", "lists", "tree")}.get(kind, ("comments", "tree"))
        mode = f'<input type="hidden" name="mode" value="{mode}">' if mode else ""
        return (f'<details class="os-pick"><summary class="ugobtn">{icon(look)} {esc(text)}</summary><form method="post" action="/archive/{action}">{self.token(following)}'
                f'<input type="hidden" name="kind" value="{kind}"><input type="hidden" name="target" value="{esc(target)}">{mode}{self.choices(names)}'
                f'<button class="ugobtn mt-1">{icon("fas fa-fw fa-play")} {esc(go)}</button></form></details>')

    def start_button(self, kind: str, target: str, text: str, look: str = "fas fa-fw fa-plus", mode: str = "", following: str = "/library", wants: str = "") -> str:
        """A button that starts a job: a small form of its own."""
        return (f'<form method="post" action="/archive/start" class="d-inline">{self.token(following)}<input type="hidden" name="kind" value="{kind}">'
                f'<input type="hidden" name="target" value="{esc(target)}"><input type="hidden" name="mode" value="{mode}">'
                + ("".join(f'<input type="hidden" name="want" value="{esc(want)}">' for want in wants.split(",")) + '<input type="hidden" name="picked" value="1">' if wants else "")
                + f'<button class="ugobtn">{icon(look)} {esc(text)}</button></form>')

    def here(self) -> str:
        """The address of this page, to come back to."""
        return self.url(page=self.args.get("page", ""), said="")

    def site_image(self, url: str) -> str:
        return self.library.href(self.library.site_file(url)) if url else ""

    def avatar(self, fsid: str, key: str, big: bool = False) -> str:
        if FSID.fullmatch(fsid or "") and PICTURE.fullmatch(key or ""):
            for kind in (("portrait", "avatar") if big else ("avatar", "portrait")):
                found = self.library.href(self.library.file(kind, fsid, key))
                if found:
                    return found
        return self.site_image("/theatre_assets/images/default-icon.gif") or BLANK

    def thumb(self, fsid: str, flipnote: str) -> str:
        if FSID.fullmatch(fsid or "") and FLIPNOTE.fullmatch(flipnote or ""):
            return self.library.href(self.library.file("thumb", fsid, flipnote)) or BLANK
        return BLANK

    def preview(self, row) -> str:
        """The attribute that lets a picture in a list play its Flipnote while the mouse is on it."""
        video = self.library.href(self.library.file("mp4", row["fsid"], row["id"])) if row["mp4"] else ""
        return f' data-video="{esc(video)}"' if video else ""

    def channel_icon(self, channel: str) -> str:
        return self.library.href(self.library.channel_file(channel)) or BLANK

    def plus_badge(self) -> str:
        image = self.site_image("/theatre_assets/images/badge/plus_badge_text_black.png")
        return f' <img src="{image}" alt="Sudomemo Plus" title="Sudomemo Plus" class="os-plus">' if image else ""

    @staticmethod
    def user_title(row) -> str:
        if not row["title"]:
            return ""
        tone = re.sub(r"[^\w-]", "", row["title_tone"] or "")
        return f'<span class="sm-user-title sm-user-title--token sm-user-title--{tone}">{esc(row["title"])}</span>'

    def rank_chip(self, rank) -> str:
        return f'<span class="os-rank" title="Rank when archived"><i aria-hidden="true" class="fas fa-fw fa-crown"></i> {count(rank)}</span>' if rank else ""

    # Flipnote lists ----------------------------------------------------

    _TILE_SQL = ("SELECT f.*, COALESCE(c.name, p.name) AS creator, COALESCE(NULLIF(c.avatar, ''), p.avatar) AS creator_avatar, c.rank AS creator_rank "
                 "FROM flipnotes f LEFT JOIN creators c ON c.fsid=f.fsid LEFT JOIN people p ON p.fsid=f.fsid")

    @staticmethod
    def names(row) -> tuple[str, str]:
        """(a Flipnote's title, its creator's name), whatever is known of them."""
        name = row["creator"] or row["author"] or row["fsid"]
        return row["title"] or f"Flipnote by {name}", name

    def tile(self, row, avatar: bool = True, position: int = 0, query: str = "") -> str:
        title, name = self.names(row)
        picture = (f'<img class="flipnote-profile-image" src="{self.avatar(row["fsid"], row["creator_avatar"])}" alt="">'
                   if avatar else "")
        rank = f" · #{count(row['creator_rank'])}" if row["creator_rank"] else ""
        return self._tile(row["id"], title, self.thumb(row["fsid"], row["id"]),
                          picture + self.person(row["fsid"], name, more=f' title="{esc(name)}{rank}"'),
                          row["memo_plus"], row["spinoff"], row["stars"], position, self.preview(row), query, here=True)

    def outside_tile(self, tile: dict, position: int = 0, query: str = "") -> str:
        """A Flipnote from a playlist or a shelf; it links to Sudomemo until it is saved here."""
        flipnote, fsid = str(tile.get("id") or ""), str(tile.get("fsid") or "")
        if not FLIPNOTE.fullmatch(flipnote):
            return ""
        row = self.db.execute(f"{self._TILE_SQL} WHERE f.id=?", (flipnote,)).fetchone()
        if row:
            return self.tile(row, position=position, query=query)
        face = str(tile.get("avatar") or "")
        picture = f'<img class="flipnote-profile-image" src="{self.avatar(fsid, face)}" alt="">' if face else ""
        return self._tile(flipnote, str(tile.get("title") or flipnote), self.thumb(fsid, flipnote),
                          picture + self.person(fsid, str(tile.get("name") or "")), tile.get("memo_plus"), tile.get("spinoff"),
                          number(tile.get("stars")) or 0, position, "")

    def _tile(self, flipnote, title, thumb, username, memo_plus, spinoff, stars, position, preview, query="", here=False) -> str:
        badges = "".join(f'<span class="flipnote-item-badge"><img src="{image}" alt="" aria-hidden="true"></span>'
                         for wanted, name in ((memo_plus, "mplus"), (spinoff, "spinoff"), (True, "stars")) if wanted
                         for image in [self.site_image(f"/theatre_assets/images/movie-icon/icon-{name}.png")] if image)
        place = (f'<div class="flipnote-item-badge-wrapper"><div class="flipnote-item-badge">{position}</div></div>'
                 if position else "")
        picture = f'<img alt="{esc(title)}" class="thumb" height="96" width="128" loading="lazy" src="{thumb}"{preview}>'
        return (f'<li class="flipnote-list-item"{f""" data-flipnote="{flipnote}" data-name="{esc(title)}" """ if here else ""}><div class="flipnote-item-thumb">{place}'
                + self.anchor(f"/watch/{flipnote}", picture, "thumb-container", f' title="{esc(title)}" aria-label="{esc(title)}"', query)
                + f'</div><div class="flipnote-item-info"><span class="username">{username}</span>{badges}'
                f'<span class="starcount"> {count(stars)} </span></div></li>')

    @staticmethod
    def grid(tiles: list[str], empty: str = "No Flipnotes here.") -> str:
        inside = f'<ul class="flipnote-list">{"".join(tiles)}</ul>' if tiles else f'<p class="os-empty">{empty}</p>'
        return f'<div class="flipnote-grid mx-3 mx-sm-0"><div class="grid-body"><div class="movielist">{inside}</div></div></div>'

    def page_number(self, total: int, size: int = PAGE_SIZE) -> tuple[int, int]:
        pages = max(1, -(-total // size))
        return min(max(1, number(self.args.get("page")) or 1), pages), pages

    def pager(self, page: int, pages: int, classes: str = "") -> str:
        if pages <= 1:
            return ""
        buttons = [f'<a class="ugobtn" href="{esc(self.url(page=page - 1 if page > 2 else ""))}">Prev</a>'] if page > 1 else []
        near = [number_ for number_ in range(1, pages + 1) if number_ in (1, pages) or abs(number_ - page) <= 1]
        last = 0
        for number_ in near:
            if number_ > last + 1:
                buttons.append('<span class="ugobtn ugobtn-noclick">…</span>')
            last = number_
            buttons.append(f'<span class="ugobtn ugobtn-current ugobtn-noclick" aria-current="page">{number_}</span>' if number_ == page
                           else f'<a class="ugobtn" href="{esc(self.url(page=number_ if number_ > 1 else ""))}">{number_}</a>')
        if page < pages:
            buttons.append(f'<a class="ugobtn" href="{esc(self.url(page=page + 1))}">Next</a>')
        return f'<div class="ugobtn-group os-pager {classes}" role="group" aria-label="Pages">{"".join(buttons)}</div>'

    def wanted(self, fixed: tuple = (), values: tuple = ()) -> tuple[str, list]:
        """The WHERE part for the filters in this address."""
        where, inputs = ["1", *fixed], list(values)
        if DIGITS.fullmatch(self.args.get("channel", "")):
            where.append("f.channel=?")
            inputs.append(self.args["channel"])
        if DIGITS.fullmatch(self.args.get("category", "")):
            where.append("f.channel IN (SELECT id FROM channels WHERE category=?)")
            inputs.append(int(self.args["category"]))
        if FSID.fullmatch(self.args.get("by", "")):
            where.append("f.fsid=?")
            inputs.append(self.args["by"])
        if re.fullmatch(r"\d{4}", self.args.get("year", "")):
            where.append("f.uploaded LIKE ?")
            inputs.append(self.args["year"] + "%")
        kind = KINDS.get(self.args.get("kind", ""), KINDS[""])[1]
        if kind:
            where.append(kind)
        words = fold(self.args.get("find", "")).split()
        for word in words:
            where.append("f.fold LIKE ? ESCAPE '\\'")
            inputs.append(like(word))
        return " AND ".join(where), inputs

    def flipnotes(self, sort: str, where: str, inputs: list, size: int = PAGE_SIZE, avatar: bool = True) -> tuple[int, str, str]:
        """(how many, grid, pager) for one page of a sorted, filtered list."""
        if sort == "featured":
            where += " AND COALESCE(f.badges, '[]') NOT IN ('', '[]')"
        if sort in STAR_COLORS:
            where += f" AND f.{sort}>0"
        order = SORTS[sort][1]
        if sort == "random":
            seed = number(self.args.get("seed")) or secrets.randbelow(9000) + 1000
            self.args["seed"] = str(seed)
            order = f"(f.rowid * {int(seed) * 7919 + 1}) % 1000003"
        total = self.db.execute(f"SELECT COUNT(*) FROM flipnotes f LEFT JOIN creators c ON c.fsid=f.fsid WHERE {where}",
                                inputs).fetchone()[0]
        page, pages = self.page_number(total, size)
        rows = self.db.execute(f"{self._TILE_SQL} WHERE {where} ORDER BY {order} LIMIT ? OFFSET ?",
                               [*inputs, size, (page - 1) * size]).fetchall()
        return total, self.grid([self.tile(row, avatar) for row in rows]), self.pager(page, pages)

    def dropdown(self, name: str, options: list[tuple[str, str]], chosen: str, label: str) -> str:
        items = "".join(f'<option value="{esc(value)}"{" selected" if value == chosen else ""}>{esc(text)}</option>'
                        for value, text in options)
        return (f'<div class="theatre-dropdown-container ugodropdown-container d-inline-block"><select name="{name}" '
                f'class="theatre-dropdown ugodropdown" aria-label="{esc(label)}" data-submit>{items}</select></div>')

    def filters(self, action: str, sort: str, fixed: tuple = (), values: tuple = (), hide: tuple = (),
                keep: dict | None = None, first: str = "") -> str:
        """The sort and filter menus. Only choices that exist in this list are offered."""
        base = " AND ".join(["1", *fixed])
        menus = [f'<input type="hidden" name="{name}" value="{esc(value)}">' for name, value in (keep or {}).items()]
        menus.append(self.dropdown("sort", ([("", first)] if first else []) + [(key, SORTS[key][0]) for key in SORTS], sort, "Sort"))
        if "category" not in hide:
            names = self.app.categories()
            found = self.db.execute(f"SELECT ch.category, COUNT(*) FROM flipnotes f JOIN channels ch ON ch.id=f.channel WHERE {base} "
                                    "AND ch.category IS NOT NULL GROUP BY ch.category ORDER BY ch.category", values).fetchall()
            menus.append(self.dropdown("category", [("", "All categories")] + [
                (str(row[0]), f"{names.get(row[0], row[0])} ({row[1]})") for row in found], self.args.get("category", ""), "Category"))
        if "channel" not in hide:
            category = number(self.args.get("category"))
            found = self.db.execute(f"SELECT f.channel, COALESCE(ch.name, f.channel), COUNT(*) FROM flipnotes f LEFT JOIN channels ch "
                                    f"ON ch.id=f.channel WHERE {base} AND COALESCE(f.channel, '')!='' "
                                    + ("AND ch.category=? " if category else "") + "GROUP BY f.channel ORDER BY 3 DESC, 2",
                                    [*values, *([category] if category else [])]).fetchall()
            menus.append(self.dropdown("channel", [("", "All channels")] + [(row[0], f"{row[1]} ({row[2]})") for row in found],
                                       self.args.get("channel", ""), "Channel"))
        if "by" not in hide:
            found = self.db.execute(f"SELECT f.fsid, COALESCE(c.name, p.name, f.author, f.fsid), COUNT(*) FROM flipnotes f LEFT JOIN creators c ON c.fsid=f.fsid "
                                    f"LEFT JOIN people p ON p.fsid=f.fsid WHERE {base} GROUP BY f.fsid ORDER BY f.fsid=? DESC, 3 DESC LIMIT 300",
                                    [*values, self.args.get("by", "")]).fetchall()  # a channel can have thousands
            menus.append(self.dropdown("by", [("", "All creators")] + [(row[0], f"{row[1]} ({row[2]})") for row in sorted(found, key=lambda row: fold(row[1]))],
                                       self.args.get("by", ""), "Creator"))
        menus.append(self.dropdown("kind", [(key, text) for key, (text, _sql) in KINDS.items()], self.args.get("kind", ""), "Kind"))
        years = self.db.execute(f"SELECT DISTINCT substr(f.uploaded, 1, 4) FROM flipnotes f WHERE {base} AND f.uploaded!='' ORDER BY 1 DESC",
                                values).fetchall()
        menus.append(self.dropdown("year", [("", "Any year")] + [(row[0], row[0]) for row in years], self.args.get("year", ""), "Year"))
        if "find" not in hide:
            menus.append(f'<input type="search" name="find" class="os-input os-find" value="{esc(self.args.get("find", ""))}" '
                         'placeholder="Title or description" aria-label="Words in the title or description">')
        menus.append(self.several("flipnote"))
        return (f'<form method="get" action="{esc(action)}" class="os-filters">{"".join(menus)}'
                '<noscript><button class="ugobtn">Show</button></noscript></form>')

    # the frame around every page ----------------------------------------

    def stamp(self, text: str, table: str = "") -> str:
        """The archive date at the bottom, with earlier copies to compare."""
        return (f'<div class="row os-stamp-row"><div class="col-md-12 px-0"><div class="card panel-common panel-body-only mb-3 os-stamp">'
                f'<div class="card-body theme-panel-body py-2"><i aria-hidden="true" class="fas fa-fw fa-archive"></i> {text}{table}</div></div></div></div>')

    def history(self, table: str, key: str, value: str, columns: dict) -> str:
        """Numbers of every archived copy, newest first, with the change since the one before."""
        rows = self.db.execute(f"SELECT * FROM {table} WHERE {key}=? ORDER BY archived_at DESC", (value,)).fetchall()
        if len(rows) < 2:
            return ' <span class="os-quiet">Only one copy so far; archive it again later to compare.</span>'
        used = {name: label for name, label in columns.items() if any(row[name] for row in rows)}
        body = ""
        for position, row in enumerate(rows):
            before = rows[position + 1] if position + 1 < len(rows) else None
            cells = ""
            for name in used:
                new, old = row[name], before[name] if before is not None else None
                # a smaller rank number is a better rank, so its arrow points the other way
                shown = change(-(new or 0), -(old or 0)) if name == "rank" and new and old else change(new, old)
                cells += f"<td>{'–' if new is None else count(new)}{shown}</td>"
            body += f"<tr><td>{esc(shown_time(row['archived_at']))}</td>{cells}</tr>"
        head = "".join(f"<th>{label}</th>" for label in used.values())
        return (f'<details class="os-history"><summary>Compare {len(rows)} copies</summary><div class="os-scroll"><table>'
                f"<thead><tr><th>Archived</th>{head}</tr></thead><tbody>{body}</tbody></table></div></details>")

    def layout(self, kind: str, title: str, body: str, stamp: str = "") -> str:
        head, body_class = self.app.look(kind)
        menu = [("/browse/hot", "sf sf--fw sf--flipnote-frog", "Flipnotes"), ("/categories/", "sf sf--channels sf-header", "Channels"),
                ("/news/", "fas fa-fw fa-newspaper", "News"), ("/creators", "fas fa-fw fa-crown", "Creators"),
                ("/groups", "fas fa-fw fa-layer-group", "Groups")]
        right = [("/search/", "fa fa-fw fa-search", "Search"), ("/library", "fas fa-fw fa-archive", "My library")]

        def items(entries):
            return "".join(f'<li class="nav-item"><a href="{href}" class="nav-link">{icon(look)} {text}</a></li>'
                           for href, look, text in entries)
        notice = self.app.take_notice(self.args.get("said", ""))
        toast = f'<div class="row"><div class="col-md-12 px-0"><div class="os-notice" role="status">{notice}</div></div></div>' if notice else ""
        here = self.here()
        if "page-inner" in body:  # as wide as the page above it
            stamp = stamp.replace("os-stamp-row", "page-inner")
        return f"""<!DOCTYPE html>
<html lang="en-US"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} - Offline Sudomemo</title><link rel="stylesheet" href="/player.css">{head}<link rel="stylesheet" href="/app.css"><script src="/app.js" defer></script></head>
<body class="{esc(body_class)}">
<div class="navbar navbar-custom fixed-top theme-navbar-background bg-crosshatch navbar-expand-md p-0" role="navigation">
<div class="container-fluid flex-row-reverse flex-md-row col-md-11"><a class="navbar-brand mx-auto ml-md-2 mr-md-3" href="/" title="Offline Sudomemo"></a>
<button type="button" class="navbar-toggler collapsed ml-2 mr-0" data-menu aria-label="Menu"><i aria-hidden="true" class="fas fa-bars fa-lg"></i></button>
<div class="navbar-collapse collapse"><ul class="nav navbar-nav theme-navbar-text">{items(menu)}</ul>
<ul class="nav navbar-nav ml-auto theme-navbar-text"><li class="nav-item os-job" hidden><a href="/library" class="nav-link"><i aria-hidden="true" class="fas fa-fw fa-sync-alt"></i> <span></span></a></li>{items(right)}</ul></div></div></div>
{toast}{body}{stamp}
<div class="theatre-footer-spacer"></div><div class="theatre-footer bg-crosshatch"><div class="footer-inner"><div class="footer-top">
<div class="footer-left"><div class="centering-mobile">Offline Sudomemo {VERSION}</div><div class="centering-mobile os-quiet">An unofficial offline copy. Flipnotes and comments belong to their creators.</div></div>
<div class="footer-right"><div class="footer-links"><div>This page</div><div class="link-divider"></div><div class="footer-link"><a class="theme-link" href="{esc(self.on_site())}" target="_blank" rel="noopener noreferrer">Open on sudomemo.net</a></div></div></div>
</div></div></div>
{self.chosen_bar() if "data-several" in body else ""}
<form id="os-add" method="post" action="/archive/add"><input type="hidden" name="token" value="{self.app.token}"><input type="hidden" name="next" value="{esc(here)}"></form>
</body></html>"""

    def on_site(self) -> str:
        """The same page on Sudomemo itself."""
        path = self.path
        if path.startswith("/browse/") and not path.startswith("/browse/song/"):
            sort = path.split("/")[2]
            path = f"/browse/{sort if sort in ('recent', 'popular', 'hot', 'random', 'featured') else 'recent'}"
        elif path.startswith("/search"):
            return f"{ORIGIN}/search/?{urllib.parse.urlencode({'q': self.args.get('q', '')})}"
        elif not path.startswith(("/user/", "/watch/", "/channel/", "/categories/", "/playlist/", "/browse/", "/news/")):
            path = "/"
        return ORIGIN + urllib.parse.quote(path, safe="/@")

    def elsewhere(self, path: str) -> str:
        """Buttons to the real page, and to old copies of it for when Sudomemo itself is gone."""
        return (f'<a class="ugobtn" href="{esc(ORIGIN + path)}" target="_blank" rel="noopener noreferrer">Open on Sudomemo</a> '
                f'<a class="ugobtn" href="https://web.archive.org/web/*/{esc(ORIGIN + path)}" target="_blank" rel="noopener noreferrer">Wayback Machine</a>')

    def missing(self, text: str, path: str = "") -> tuple[int, str]:
        wanted = things_in(ORIGIN + path)[:1] if path and not path.endswith("/genealogy") else []
        button = "".join(self.start_button(kind, target, f"Archive this {WHAT.get(kind, kind)}") + " " for kind, target in wanted)
        more = f"<p>{button}{self.elsewhere(path)}</p>" if path else ""
        return 404, self.layout("browse", "Not found", f'<div class="row pt-sm-1"><div class="col-md-12 px-0">'
                                f'{card("Not in this library", f"<p>{text}</p>{more}", "fas fa-fw fa-search")}</div></div>')

    # Flipnote lists as pages --------------------------------------------

    def home(self) -> tuple[int, str]:
        shelves = ""
        for sort in ("hot", "recent", "popular"):
            look, frog = SORT_LOOK[sort]
            rows = self.db.execute(f"{self._TILE_SQL} ORDER BY {SORTS[sort][1]} LIMIT 10").fetchall()
            more = f'<a class="ugobtn float-right" href="/browse/{sort}">See more ➜</a>'
            shelves += (f'<div class="card panel-header-only mb-3"><div class="card-header theme-panel-title panel-header-{frog}">'
                        f'<span class="card-title">{icon(look)} {SORTS[sort][0]}</span></div></div>'
                        f'{self.grid([self.tile(row) for row in rows])}<div class="clearfix mb-3">{more}</div>')
        ranking = self.ranking(self.db.execute(f"{self._CREATOR_SQL} ORDER BY {CREATOR_SORTS['rank'][1]} LIMIT 10").fetchall())
        totals = self.app.totals(self.db)
        side = (f'<section class="widget ranking mb-3"><div class="head ranking-header"><span class="heading-text">Creators</span></div>'
                f'{ranking}<a class="ugobtn float-right mb-2 mr-2" href="/creators">See more ➜</a><div class="clearfix"></div></section>'
                + card("This library", f'<p class="mb-1">{plural(totals["creators"], "creator")}, {plural(totals["flipnotes"], "Flipnote")}, '
                       f'{plural(totals["comments"], "comment")}.</p><a class="ugobtn" href="/library">{icon("fas fa-fw fa-plus")} Add more</a>',
                       "fas fa-fw fa-archive"))
        body = (f'<div class="row pt-sm-1"><div class="col-md-12 col-lg-8 px-0 mb-3">{shelves}</div>'
                f'<div class="col-md-12 col-lg-4 px-0 pl-lg-3 sidebar">{side}</div></div>')
        return 200, self.layout("browse", "Home", body)

    def browse(self, sort: str) -> tuple[int, str]:
        where, inputs = self.wanted()
        total, grid, pager = self.flipnotes(sort, where, inputs)
        look, frog = SORT_LOOK.get(sort, ("fas fa-fw fa-film-alt", ""))
        note = ('<p class="os-quiet mb-1">Hot is worked out from each Flipnote\'s stars and how old it was when it was archived.</p>'
                if sort == "hot" else "")
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 col-lg-12 px-0">'
                f'{card(f"{esc(SORTS[sort][0])} Flipnotes <small>({total:,})</small>", note + self.filters("/browse/", sort) + pager, look, f"panel-header-{frog}" if frog else "", "mb-3", "p-2")}'
                f'</div><div class="col-md-12 px-sm-0 mb-3">{grid}{pager}</div></div>')
        return 200, self.layout("browse", SORTS[sort][0], body, self.list_stamp(where, inputs))

    def list_stamp(self, where: str = "1", inputs: list | tuple = (), of: str = "f") -> str:
        """When the things in a list were archived: Flipnotes (f) or creators (c)."""
        row = self.db.execute(f"SELECT MIN(NULLIF({of}.archived_at, '')), MAX(NULLIF({of}.archived_at, '')) FROM flipnotes f "
                              f"LEFT JOIN creators c ON c.fsid=f.fsid WHERE {where}", inputs).fetchone()
        if not row[1]:
            return ""
        return self.stamp(f"Archived between {esc(shown_time(row[0]))} and {esc(shown_time(row[1]))}." if row[0] != row[1]
                          else f"Archived on {esc(shown_time(row[1]))}.")

    def song(self, song: str) -> tuple[int, str]:
        row = self.db.execute("SELECT * FROM songs WHERE id=?", (song,)).fetchone()
        if not row:
            return self.missing("This song is not used by any Flipnote in this library.", f"/browse/song/{song}")
        total, grid, pager = self.flipnotes(self.sort("recent"), "f.song=?", [song])
        links = " ".join(self.anchor(str(link.get("url")), esc(link.get("text")), "ugobtn") for link in loads(row["links"], []))
        about = " · ".join(esc(text) for text in (row["artist"], row["year"], plural(total, "Flipnote")) if text)
        head = card(esc(row["title"]), f"<p>{about}</p>{links}{pager}", "fas fa-fw fa-music", extra="mb-3")
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 px-0">{head}</div>'
                f'<div class="col-md-12 px-sm-0 mb-3">{grid}{pager}</div></div>')
        return 200, self.layout("browse", row["title"], body, self.list_stamp("f.song=?", [song]))

    def sort(self, default: str) -> str:
        return self.args.get("sort") if self.args.get("sort") in SORTS else default

    # creators ------------------------------------------------------------

    _CREATOR_SQL = ("SELECT creators.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.fsid=creators.fsid) AS saved, "
                    "(SELECT COUNT(*) FROM flipnotes f WHERE f.fsid=creators.fsid AND f.ppm=1) AS originals FROM creators")

    def ranking(self, rows, start: int = 1) -> str:
        items = ""
        for position, row in enumerate(rows, start):
            shown = count(row["rank"]) if row["rank"] else "–"
            facts = [f"{count(row['stars'])} ★", plural(row["saved"], "Flipnote")]
            if row["followers"]:
                facts.append(plural(row["followers"], "follower"))
            items += (f'<div class="ranking-item os-ranking" data-creator="{row["fsid"]}" data-name="{esc(row["name"] or row["fsid"])}"><div class="rank-badge rank-{min(position, 5)}" title="Rank on Sudomemo when archived">'
                      f'{shown}</div><div class="ranking-thumb"><img src="{self.avatar(row["fsid"], row["avatar"])}" alt=""></div>'
                      f'<div class="ranking-body"><a href="/user/{row["fsid"]}@DSi" class="title">{esc(row["name"] or row["fsid"])}</a>'
                      f'<div class="meta">{" · ".join(facts)}</div></div></div>')
        return f'<div class="ranking list os-ranking-list">{items}</div>' if items else '<p class="os-empty">No creators yet.</p>'

    def creator_list(self) -> tuple[int, str]:
        sort = self.args.get("sort") if self.args.get("sort") in CREATOR_SORTS else "rank"
        total = len(self.creators)
        page, pages = self.page_number(total, 60)
        rows = self.db.execute(f"{self._CREATOR_SQL} ORDER BY {CREATOR_SORTS[sort][1]} LIMIT 60 OFFSET ?", ((page - 1) * 60,)).fetchall()
        tabs = "".join(f'<a class="ugobtn{" ugobtn-current" if key == sort else ""}" href="{esc(self.url(sort=key))}">{text}</a>'
                       for key, (text, _sql) in CREATOR_SORTS.items())
        tools = f'<div class="ugobtn-group os-switch">{tabs}</div><div class="mt-2">{self.several("creator")} <a class="ugobtn" href="/groups">{icon("fas fa-fw fa-layer-group")} Groups</a></div>{self.pager(page, pages)}'
        head = card(f"Creators <small>({total:,})</small>", tools, "fas fa-fw fa-crown", "panel-header-ranking", "mb-3", "p-2")
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 px-0 sidebar">{head}'
                f'<section class="widget ranking os-columns mb-3">{self.ranking(rows, (page - 1) * 60 + 1)}</section></div></div>')
        return 200, self.layout("categories", "Creators", body, self.list_stamp(of="c"))

    def user(self, fsid: str) -> tuple[int, str]:
        row = self.db.execute(f"{self._CREATOR_SQL} WHERE fsid=?", (fsid,)).fetchone()
        if row is None:
            return self.stranger(fsid)
        data, name = loads(row["data"], {}), row["name"] or fsid
        sort = self.sort("recent")
        where, inputs = self.wanted(("f.fsid=?",), (fsid,))
        total, grid, pager = self.flipnotes(sort, where, inputs, avatar=False)
        tagline = f'<div class="profile-tagline"><i aria-hidden="true" class="fas fa-fw fa-message"></i> {esc(row["tagline"])}</div>' if row["tagline"] else ""
        tabs = "".join(f'<a class="ugobtn{" ugobtn-current" if key == sort else ""}" href="{esc(self.url(sort=key))}">{text}</a>'
                       for key, text in (("recent", "Latest"), ("popular", "Popular"), ("hot", "Hot")))
        update = (f'<div class="follow-button"><div class="ugobtn-group">{self.picker("creator", fsid, "Update", following=self.here())}{self.group_picker("creator", fsid)}'
                  f'<button class="ugobtn" form="os-pack" title="Make a .zip with {esc(name)}, their Flipnotes and the program">Export</button>'
                  f'<a class="ugobtn" href="{ORIGIN}/user/{fsid}@DSi" target="_blank" rel="noopener noreferrer" title="On Sudomemo">{icon("fas fa-fw fa-external-link-alt os-narrow")}<span class="os-wide">On Sudomemo</span></a></div>{self.pack_form("creator", fsid)}</div>')
        head = ('<div class="card panel-common panel-body-only profile-head mb-0 mb-sm-3 border-xs-top-none border-xs-left-none border-xs-right-none">'
                f'<div id="profile-wrapper"><div class="profile-block profile-image"><img alt="{esc(name)}\'s profile picture" src="{self.avatar(fsid, row["avatar"], big=True)}"></div>'
                f'<div class="profile-block profile-user-details"><div><span class="profile-username">{esc(name)}{self.plus_badge() if row["plus"] else ""}</span></div>'
                f'<div class="profile-meta">{self.user_title(row)} {self.rank_chip(row["rank"])}</div>{tagline}</div></div>'
                f'<div class="profile-block sort-buttons theme-panel-body"><div class="profile-sort-controls"><div class="ugobtn-group" role="group">{tabs}</div>'
                f'{pager}<div class="profile-action-container profile-sort-actions">{update}</div></div></div></div>')
        look, frog = SORT_LOOK.get(sort, ("fas fa-fw fa-film-alt", ""))
        ppm = ""
        if row["originals"] < row["saved"]:
            ppm = (f'<p class="os-quiet mb-1">{icon("fas fa-fw fa-file")} {row["originals"]:,} of {row["saved"]:,} have the original .ppm file. '
                   'Is this your own Creator\'s Room? <a class="theme-link" href="/library#ppm">Add your .ppm files</a></p>')
        left = len(self.library.unsaved(fsid))
        if left:
            ppm += (f'<div class="os-quiet mb-1">{icon("fas fa-fw fa-list-ul")} {plural(left, "Flipnote")} in their playlists and on their shelves {"is" if left == 1 else "are"} '
                    f'not saved here yet ({effort(left)}). {self.picker("lists", fsid, "Save them", "fas fa-fw fa-plus")}</div>')
        listing = (f'<div class="card panel-common mb-3" id="front-recent"><div class="card-header theme-panel-title {f"panel-header-{frog}" if frog else ""}">'
                   f'<span class="card-title">{icon(look)} {"Latest" if sort == "recent" else esc(SORTS[sort][0])} <small>({total:,})</small></span></div><div class="card-body theme-panel-body p-2">'
                   f'{ppm}{self.filters(f"/user/{fsid}@DSi", sort, ("f.fsid=?",), (fsid,), ("by", "category"))}</div></div>{grid}{pager}')
        body = (f'<div class="row pt-sm-1"><div class="col-md-12 col-lg-8 px-0 mb-3">{head}{self.shelves(data)}{listing}</div>'
                f'<div class="col-md-12 col-lg-4 px-0 pl-lg-3">{self.about(row, data)}{self.used_channels(fsid)}{self.playlist_card(fsid, data)}'
                f'{self.trophies(data)}</div></div>')
        if row["archived_at"]:
            table = self.history("creator_history", "fsid", fsid, {
                "rank": "Rank", "listed": "Flipnotes", "views": "Views", "downloads": "Downloads", "followers": "Followers",
                "following": "Following", "stars": "All stars", **{color: f'<span class="starcolor-{color}">★</span>' for color in STAR_COLORS}})
            unfinished = "" if row["complete"] else " Archiving this creator has not finished yet."
            stamp = self.stamp(f"This profile was archived on <b>{esc(shown_time(row['archived_at']))}</b>.{unfinished}", table)
        else:
            stamp = self.stamp(f"Only original files have been added for this creator. {self.add_button(fsid, name, 'Archive their page too')}")
        return 200, self.layout("user", name, body, stamp)

    def shelves(self, data: dict) -> str:
        """The shelves of a profile. Each holds creators, Flipnotes or playlists."""
        html_ = ""
        for shelf in data.get("shelves") or []:
            people = [person for person in shelf.get("creators") or [] if FSID.fullmatch(str(person.get("fsid") or ""))]
            missing = [person["fsid"] for person in people if person["fsid"] not in self.creators]
            cards = "".join("<li>" + self.person(person["fsid"], person.get("name", ""), "theme-link creator-card", (
                f'<img alt="{esc(person.get("name"))}" class="creator-card-avatar" src="{self.avatar(person["fsid"], person.get("avatar"))}">'
                f'<span class="creator-card-name">{esc(person.get("name"))}</span>')) + "</li>" for person in people)
            tiles = "".join(self.outside_tile(tile) for tile in shelf.get("tiles") or [])
            piles = "".join(self.pile(entry) for entry in shelf.get("playlists") or [])
            if cards:
                inside = f'<ul class="profile-shelf-creator-list profile-shelf-scroll-list">{cards}</ul>'
            elif tiles:
                inside = f'<div class="movielist profile-shelf-scroll-list"><ul class="flipnote-list">{tiles}</ul></div>'
            elif piles:
                inside = f'<ul class="profile-shelf-playlist-list profile-shelf-playlists profile-shelf-scroll-list">{piles}</ul>'
            else:  # older versions of this program did not know shelves of playlists
                inside = '<p class="os-empty">What is on this shelf was not saved yet. Press Update above to get it.</p>'
            add = (f'<form method="post" action="/archive/add" class="os-shelf-add">{self.token(self.here())}<input type="hidden" name="fsid" value="{" ".join(missing)}">'
                   f'<button class="ugobtn">{icon("fas fa-fw fa-plus")} Archive all {len(missing)}</button></form>') if len(missing) > 1 else ""
            html_ += (f'<div class="card panel-common profile-shelf mb-0 mb-sm-3"><div class="card-header theme-panel-title profile-shelf-header">'
                      f'<span class="card-title">{icon(shelf.get("icon", ""))} {esc(shelf.get("title"))}</span></div>'
                      f'<div class="theme-panel-body profile-shelf-items-wrap py-2"><div class="profile-shelf-items">{inside}</div>{add}</div></div>')
        return f'<div class="profile-shelves">{html_}</div>' if html_ else ""

    def pile(self, entry: dict) -> str:
        """A playlist on a shelf: a little pile of pictures, the last one on top."""
        playlist, name = str(entry.get("id") or ""), str(entry.get("name") or "")
        if not DIGITS.fullmatch(playlist):
            return ""
        pictures = [self.thumb(str(tile.get("fsid")), str(tile.get("id"))) for tile in (entry.get("stack") or [])[-3:]] or [BLANK]
        below = "".join(f'<div class="stack-layer stack-layer-{len(pictures) - place}"><img class="stack-layer-thumb" src="{picture}" alt=""></div>'
                        for place, picture in enumerate(pictures[:-1], 1))
        return "<li>" + self.anchor(f"/playlist/{playlist}", f'<div class="playlist-stack">{below}<img class="playlist-thumb" src="{pictures[-1]}" alt=""></div>'
                                    f'<span class="playlist-card-title">{esc(name)}</span>', "theme-link playlist-card") + "</li>"

    def about(self, row, data: dict) -> str:
        lines = [f'<span class="d-block" title="FSID"><i aria-hidden="true" class="sf sf--fw sf--flipnote-frog"></i> {row["fsid"]}</span>']
        lines += [f'<span class="d-block">{icon(link.get("icon", ""))} {self.anchor(str(link.get("url")), esc(link.get("text")))}</span>'
                  for link in data.get("links") or []]
        stats = ""
        for stat in data.get("stats") or []:
            label, text = str(stat.get("label") or ""), esc(stat.get("text"))
            tone = {"Views": "comments", "Downloads": "downloads", "Following": "follow", "Followers": "follow"}.get(label, "flipnotes")
            if label == "Rank":
                delta = row["rank_delta"]
                if delta:
                    color, way = ("#28a745", "up") if delta > 0 else ("#dc3545", "down")
                    text += (f' <span class="rank-delta" title="Change shown by Sudomemo that day"><i aria-hidden="true" class="fas fa-arrow-{way}" style="color:{color}"></i>'
                             f'<span style="color:{color}">{delta:+,}</span></span>')
            elif label == "Stars":
                text = star_spans(row) or "0"
            elif label == "My Theme":
                picture = self.site_image(str((data.get("theme") or {}).get("image") or ""))
                image = f'<img class="profile-theme-thumbnail" alt="" src="{picture}">' if picture else ""
                text = (f'<span class="profile-theme-row">{image}'
                        f'<span class="profile-theme-meta"><span>{text}</span></span></span>')
            stats += (f'<li><span class="py-1 text-center {tone}">{icon(stat.get("icon", ""))} {esc(label)}</span>'
                      f'<span class="text-center my-auto px-1">{text}</span></li>')
        flags = "".join(f'<li><img alt="{esc(flag.get("name"))}" title="{esc(flag.get("name"))}" src="{image}"></li>'
                        for flag in data.get("flags") or []
                        for image in [self.site_image(f"/theatre_assets/images/flags/{re.sub('[^a-z]', '', str(flag.get('code')))}.gif")] if image)
        countries = (f'<div><div class="star-country-index">{esc(data.get("flags_text"))}</div><ul class="star-country-flag">{flags}</ul></div>'
                     if flags else "")
        others = [other[0] for other in self.db.execute(
            "SELECT author, COUNT(*) FROM flipnotes WHERE fsid=? AND author NOT IN ('', ?) GROUP BY author ORDER BY 2 DESC LIMIT 8",
            (row["fsid"], row["name"] or ""))]
        if others:
            lines.append(f'<span class="d-block" title="Names on their Flipnotes">{icon("fas fa-fw fa-signature")} Also: {esc(", ".join(others))}</span>')
        return (f'<div class="card panel-common mb-sm-3 profile-about-card"><div class="card-header theme-panel-title"><span class="card-title">'
                f'<i aria-hidden="true" class="fas fa-fw fa-id-card"></i> About {esc(row["name"] or row["fsid"])}</span></div><div class="card-body theme-panel-body py-2">'
                f'<div class="profile-details profile-stats-meta">{"".join(lines)}</div><div class="pt-2" id="profile-stats"><ul>{stats}</ul></div>{countries}</div></div>')

    def used_channels(self, fsid: str) -> str:
        rows = self.db.execute("SELECT f.channel, COALESCE(ch.name, f.channel) AS name, COUNT(*) AS used FROM flipnotes f LEFT JOIN channels ch "
                               "ON ch.id=f.channel WHERE f.fsid=? AND COALESCE(f.channel, '')!='' GROUP BY f.channel ORDER BY used DESC, name", (fsid,)).fetchall()
        items = "".join(f'<li><img src="{self.channel_icon(row["channel"])}" alt="" class="channel-icon">'
                        f'<a class="theme-link" href="{esc(self.url(channel=row["channel"]))}">{esc(row["name"])}</a> <small>({row["used"]:,})</small></li>' for row in rows)
        return card("Channels", f'<ul class="os-channels">{items}</ul>', "sf sf--channels sf-header") if rows else ""

    def playlist_card(self, fsid: str, data: dict) -> str:
        rows = self.db.execute("SELECT id, name FROM playlists WHERE fsid=? ORDER BY modified DESC", (fsid,)).fetchall()
        known = {row["id"] for row in rows}
        entries = [(row["id"], row["name"]) for row in rows] + [
            (str(item.get("id")), str(item.get("name"))) for item in data.get("playlists") or [] if item.get("id") not in known]
        items = "".join(f'<li>{self.anchor(f"/playlist/{playlist}", f"<span>{esc(name)}</span>", "theme-link profile-playlist")}</li>'
                        for playlist, name in entries if DIGITS.fullmatch(playlist))
        return (f'<div class="card panel-common mb-sm-3"><div class="card-header theme-panel-title"><span class="card-title"><i aria-hidden="true" class="fas fa-fw fa-list-ul"></i> '
                f'Playlists</span></div><ul class="profile-playlist-list card-body theme-panel-body py-2">{items}</ul></div>') if items else ""

    def trophies(self, data: dict) -> str:
        cards = ""
        for case in data.get("trophies") or []:
            items = "".join(f'<li><img src="{self.site_image(str(item.get("image"))) or BLANK}" alt="{esc(item.get("title"))}" title="{esc(item.get("title"))}"></li>'
                            for item in case.get("items") or [])
            cards += card(esc(case.get("title")), f'<ul class="profile-trophy-list">{items}</ul>', str(case.get("icon") or ""), "panel-header-trophies")
        return cards

    def stranger(self, fsid: str) -> tuple[int, str]:
        """Someone who is not in the library: what is here because of others, and how to add them."""
        person = self.db.execute("SELECT * FROM people WHERE fsid=?", (fsid,)).fetchone()
        name = person["name"] if person else fsid
        comments = self.db.execute("SELECT c.*, f.title AS on_title FROM comments c LEFT JOIN flipnotes f ON f.id=c.flipnote WHERE c.fsid=? "
                                   "ORDER BY c.at DESC LIMIT 30", (fsid,)).fetchall()
        written = self.db.execute("SELECT COUNT(*) FROM comments WHERE fsid=?", (fsid,)).fetchone()[0]
        given = self.db.execute("SELECT COUNT(DISTINCT target) FROM givers WHERE fsid=?", (fsid,)).fetchone()[0]
        said = "".join(f'<li class="comment"><p class="mb-1"><small>{esc((row["at"] or "").replace("T", " "))} on <a class="theme-link" href="/watch/{row["flipnote"]}">'
                       f'{esc(row["on_title"] or row["flipnote"])}</a></small></p>{self.comment_body(row)}</li>' for row in comments)
        total, grid, pager = self.flipnotes(self.sort("recent"), "f.fsid=?", [fsid])
        seen = [plural(written, "comment")] if written else []
        seen += [f"stars on {given:,} Flipnotes or comments" if given != 1 else "stars on 1 Flipnote or comment"] if given else []
        buttons = f'<p>{self.add_button(fsid, name, "Archive this creator")} {self.elsewhere(f"/user/{fsid}@DSi")}</p>'
        about = (f'<div class="d-flex os-gap"><img class="creator-card-avatar" src="{self.avatar(fsid, person["avatar"] if person else "")}" alt="">'
                 f'<div><p>{esc(name)} is not in your library yet.</p>{buttons}'
                 + (f'<p class="os-quiet">Seen here: {", ".join(seen)}.</p>' if seen else "") + "</div></div>")
        made = (f'{card(f"Their Flipnotes in this library <small>({total:,})</small>", "<p>These were saved with a playlist, a shelf or a channel.</p>" + pager, "sf sf--fw sf--flipnote-frog", extra="mb-3")}'
                f'{grid}<p class="mb-3"><a class="ugobtn" href="/library/remove/{fsid}">{icon("fas fa-fw fa-trash")} Remove these</a></p>') if total else ""
        body = (f'<div class="row pt-sm-1"><div class="col-md-12 px-0">{card(esc(name), about, "fas fa-fw fa-user", extra="mb-3")}{made}'
                + (card("Comments they left in this library" if written <= len(comments) else f"The newest {len(comments)} comments they left in this library", f'<ul class="commentlist">{said}</ul>', "fas fa-fw fa-comments", "panel-header-comments", "mb-3") if said else "")
                + "</div></div>")
        return 200 if person or total else 404, self.layout("browse", name, body)

    # one Flipnote ---------------------------------------------------------

    def watch(self, flipnote: str) -> tuple[int, str]:
        row = self.db.execute(self._TILE_SQL.replace("SELECT ", "SELECT c.plus, ", 1) + " WHERE f.id=?", (flipnote,)).fetchone()
        if row is None:
            return self.missing(f"Flipnote {esc(flipnote)} has not been archived.", f"/watch/{flipnote}")
        title, _name = self.names(row)
        body = (f'<div class="row pt-sm-1"><div id="left-sidebar" class="col-12 col-lg-3 col-xl-3 ml-lg-auto px-0 order-3 order-lg-1 order-xl-1">'
                f'{self.details(row)}{self.groups_card(row)}{self.song_card(row)}{self.original_card(row)}</div>'
                f'<div id="center-column" class="col-12 col-lg-7 col-xl-6 px-0 mr-lg-auto px-lg-3 order-1 order-xl-2">{self.player(row, title)}'
                f'{self.watch_info(row, title)}{self.comments(row)}</div>'
                f'<div id="playlist-and-feed-sidebar" class="col-12 col-xl-3 px-0 order-2 order-xl-3">{self.watch_playlist(row)}{self.watch_next(row)}</div></div>')
        if row["archived_at"]:
            table = self.history("flipnote_history", "id", flipnote, {
                "plays": "Plays", "downloads": "Downloads", "comments": "Comments", "stars": "All stars",
                **{color: f'<span class="starcolor-{color}">★</span>' for color in STAR_COLORS}})
            gone = f" It was no longer listed on Sudomemo on {esc(shown_time(row['gone']))}." if row["gone"] else ""
            update = self.picker("flipnote", flipnote, "Update", mode="full", following=self.here())
            stamp = self.stamp(f"This Flipnote was archived on <b>{esc(shown_time(row['archived_at']))}</b>.{gone} {update}", table)
        else:
            stamp = self.stamp("This Flipnote is not on the creator's public page; only its original file was added.")
        return 200, self.layout("watch", title, body, stamp)

    def details(self, row) -> str:
        name = row["author"] or row["creator"] or row["fsid"]
        channel = self.db.execute("SELECT * FROM channels WHERE id=?", (row["channel"],)).fetchone() if row["channel"] else None
        picture = self.library.href(self.library.channel_file(row["channel"])) if row["channel"] else ""
        where = (f'<a href="/channel/{row["channel"]}">{esc(channel["name"] if channel else row["channel"])}</a>' if row["channel"] else "–")
        if picture:
            where = f'<img src="{picture}" alt=""> {where}'
        cells = [("flipnotes", "fa fa-fw fa-play", "Plays", row["plays"]), ("downloads", "fa fa-fw fa-download", "Downloads", row["downloads"]),
                 ("comments", "fas fa-fw fa-comments", "Comments", row["comments"]), ("flipnote-id", "fas fa-fw fa-chain", "Flipnote ID", row["short_id"]),
                 ("flipnote-id", "fas fa-fw fa-tv", "Channel", None), ("normal", "fad fa-fw fa-globe-americas", "Region", row["region"])]
        stats = ""  # the site's styles go by position, so all six are always there
        for tone, look, label, value in cells:
            shown = where if label == "Channel" else count(value) if isinstance(value, int) else esc(value) or "–"
            extra = " px-1 my-1 os-channel" if label == "Channel" else ""
            stats += f'<li><span class="py-1 text-center {tone}">{icon(look)} {label} </span><span class="text-center{extra}">{shown}</span></li>'
        plus = self.plus_badge() if row["plus"] else ""
        look = "theme-link flipnote-title-link"
        face = self.person(row["fsid"], name, look, f'<img class="os-details-avatar" src="{self.avatar(row["fsid"], row["creator_avatar"])}" alt="">', add=False)
        more = ""
        if row["fsid"] not in self.creators:
            others = self.db.execute("SELECT COUNT(*) FROM flipnotes WHERE fsid=? AND id!=?", (row["fsid"], row["id"])).fetchone()[0]
            more = f'<div><a class="theme-link" href="/browse/recent?by={row["fsid"]}">{plural(others, "more Flipnote")} by them here</a></div>' if others else ""
        return (f'<div class="card panel-common mb-sm-3 watch-details-card"><div class="card-header theme-panel-title"><span class="card-title">'
                f'<i aria-hidden="true" class="fa fa-fw fa-info-circle"></i> Details </span></div><div class="card-body theme-panel-body p-3"><div class="details-profile-container d-flex">'
                f'<div class="profile-left">{face}</div>'
                f'<div class="profile-right"><div><span class="name">{self.person(row["fsid"], name, look + " os-details-name")}</span>{plus} {self.rank_chip(row["creator_rank"])}</div>'
                f'<span class="name">{esc(site_time(row["uploaded"]))}</span>{more}</div></div><div id="flipnote-stats" class="pt-3"><ul>{stats}</ul></div>'
                f'<hr class="mt-1 mb-2">{self.save_links(row)}</div></div>')

    def save_links(self, row) -> str:
        links = []
        for kind, text in (("mp4", "Video (.mp4)"), ("ppm", "Original (.ppm)"), ("thumb", "Picture (.png)")):
            href = self.library.href(self.library.file(kind, row["fsid"], row["id"]))
            if href:
                links.append(f'<a class="theme-link" href="{href}" download="{row["id"]}.{_FILE_TYPES[kind]}"><i aria-hidden="true" class="fas fa-fw fa-download"></i> {text}</a>')
        if not row["ppm"]:
            links.append('<a class="theme-link" href="/library#ppm"><i aria-hidden="true" class="fas fa-fw fa-plus"></i> Add the original (.ppm)</a>')
        packed = f'<button class="ugobtn" form="os-pack">{icon("fas fa-fw fa-file-archive")} Export with the program</button>'
        return f'<div class="os-save">{"".join(links)}</div><div class="mt-2" title="One .zip with this Flipnote, its comments and stars, and the program to watch it">{packed}{self.pack_form("flipnote", row["id"])}</div>'

    def pack_form(self, field: str, target: str) -> str:
        """What a button with form="os-pack" sends: make a .zip of just this, with the program."""
        return (f'<form id="os-pack" method="post" action="/library/export" hidden>{self.token()}<input type="hidden" name="kind" value="some">'
                f'<input type="hidden" name="{field}" value="{esc(target)}"></form>')

    def song_card(self, row) -> str:
        song = self.db.execute("SELECT * FROM songs WHERE id=?", (row["song"],)).fetchone() if row["song"] else None
        if not song:
            return ""
        lines = "".join(f'<span class="d-block"><i aria-hidden="true" class="fas fa-fw {look} mr-2"></i> {esc(text)}</span>' for look, text in (
            ("fa-music", song["title"]), ("fa-user", song["artist"]), ("fa-clock", song["year"]),
            ("fa-stopwatch", f"Starts at {row['song_start']}" if row["song_start"] else "")) if text)
        used = self.db.execute("SELECT COUNT(*) FROM flipnotes WHERE song=?", (row["song"],)).fetchone()[0]
        links = [f'<div class="mb-1"><i aria-hidden="true" class="fa fa-fw fa-search"></i> <a class="theme-link" href="/browse/song/{row["song"]}">{plural(used, "Flipnote")} with this song</a></div>']
        links += [f'<div class="mb-1"><i aria-hidden="true" class="fas fa-fw fa-external-link-alt"></i> {self.anchor(str(link.get("url")), esc(link.get("text")))}</div>' for link in loads(song["links"], [])]
        return card("Song", f'<div class="ml-2">{lines}</div><div class="my-2 ml-2">{"".join(links)}</div>', "fas fa-fw fa-music", body_class="px-2")

    def original_card(self, row) -> str:
        original = loads(row["original"], {})
        family = self.db.execute("SELECT parent FROM family WHERE id=?", (row["id"],)).fetchone()
        parent = original.get("id") or (family["parent"] if family else "")
        inside = ""
        if parent and FLIPNOTE.fullmatch(str(parent)):
            known = self.db.execute(f"{self._TILE_SQL} WHERE f.id=?", (parent,)).fetchone()
            if known:
                inside = f'<ul class="flipnote-list os-one">{self.tile(known)}</ul>'
        text = clean_html(str(original.get("html") or ""), self.link)
        fsid = str(original.get("fsid") or "")
        if fsid and FSID.fullmatch(fsid) and fsid not in self.creators:
            text += f"<p>{self.add_button(fsid, '', 'Archive the original creator')}</p>"
        return card("Original Flipnote", inside + text, "fas fa-fw fa-project-diagram") if inside or text else ""

    def player(self, row, title: str) -> str:
        ppm = self.library.href(self.library.file("ppm", row["fsid"], row["id"])) if part_file(self.library, PLAYER) else ""
        video, views, buttons = self.video(row, bool(ppm), True), "", ""
        if ppm:
            views += f'<div data-view="ppm"><flipnote-player src="{ppm}" width="100%" controls></flipnote-player></div>'
            buttons += '<button type="button" class="ugobtn" data-show="ppm">Original Flipnote (.ppm)</button>'
        if video:
            views += f'<div data-view="mp4"{" hidden" if ppm else ""}>{video}</div>'
            buttons += f'<button type="button" class="ugobtn" data-show="mp4">{"Video with memo+" if row["memo_plus"] else "Video"} (.mp4)</button>'
        if not views:
            views = f'<img src="{self.thumb(row["fsid"], row["id"])}" alt="{esc(title)}" class="os-still"><p class="os-empty">The video is not in this library.</p>'
        script = '<script src="/flipnote.js" defer></script>' if ppm else ""
        switch = f'<div class="ugobtn-group os-switch">{buttons}</div>' if buttons.count("<button") > 1 else ""
        return (f'<div class="card panel-common panel-body-only flipnote-player-card"><div class="card-body theme-panel-body px-0 pt-0 pl-sm-3 pr-sm-3 pt-sm-3 pb-3">'
                f'<div class="flipnote-container flipnote-player-shell os-player" data-player>{views}</div>{switch}{script}</div></div>')

    def video(self, row, original: bool = False, keys: bool = False) -> str:
        """A video in a player that looks and works like Sudomemo's own; app.js brings it to life. ``original``: its
        memo+ button can switch to the original file; ``keys``: it listens to the arrow keys. '' without a video."""
        mp4 = self.library.href(self.library.file("mp4", row["fsid"], row["id"]))
        if not mp4:
            return ""
        marks = (" data-keys" if keys else "") + (" data-original" if original and row["memo_plus"] else "")
        return (f'<div class="player" data-frames="{int(row["frames"] or 0)}" data-speed="{int(row["speed"] or 0)}"{marks}><div class="player__stage">'
                f'<video class="player__video" controls{"" if row["loops"] == 0 else " loop"} playsinline preload="metadata" poster="{self.thumb(row["fsid"], row["id"])}" src="{mp4}"></video></div></div>')

    def star_line(self, target: str, row) -> str:
        """Star counts, and who gave them."""
        rows = self.db.execute("SELECT g.color, g.fsid, g.count, p.name, p.avatar FROM givers g LEFT JOIN people p ON p.fsid=g.fsid "
                               "WHERE g.target=? ORDER BY g.count DESC", (target,)).fetchall()
        totals = {color: sum(item["count"] for item in rows if item["color"] == color) for color in STAR_COLORS}
        if not any(totals.values()):
            stars = row["stars"] if row is not None else 0
            return f'<span class="star-span starcolor-yellow">★{count(stars)}</span>' if stars else ""
        people = "".join(f'<li><img src="{self.avatar(item["fsid"], item["avatar"])}" alt="">{self.person(item["fsid"], item["name"])}'
                         f'<span class="star-span starcolor-{item["color"]}">★{count(item["count"])}</span></li>'
                         for color in STAR_COLORS for item in rows if item["color"] == color)
        return f'<details class="os-stars"><summary>{star_spans(totals)}</summary><ul>{people}</ul></details>'

    def watch_info(self, row, title: str) -> str:
        badges = ""
        for badge in loads(row["badges"], []):
            inside = (f'<div class="flipnote-badge {esc(re.sub(r"[^a-z0-9 -]", "", str(badge.get("class") or "")))}">{icon(str(badge.get("icon") or ""))} '
                      f'{esc(badge.get("text"))}</div>')
            badges += self.anchor(str(badge["url"]), inside, "") if badge.get("url") else inside
        description = clean_html(row["description"], self.link)
        text = f'<div class="flipnote-description">{description}</div>' if description else ""
        relatives = self.db.execute("SELECT COUNT(*) FROM family WHERE parent=?", (row["id"],)).fetchone()[0]
        tree = ""
        if relatives or self.db.execute("SELECT 1 FROM family WHERE id=? AND parent!=''", (row["id"],)).fetchone():
            spinoffs = f" ({plural(relatives, 'spin-off')})" if relatives else ""
            tree = (f'<div class="mx-auto text-right pt-3"><a href="/watch/{row["id"]}/genealogy" class="theme-link mr-2 mr-sm-0">'
                    f'<i aria-hidden="true" class="fa fa-sitemap"></i> Genealogy{spinoffs}</a></div>')
        return (f'<div class="card panel-common panel-body-only mb-sm-3 flipnote-details-card"><div class="card-body theme-panel-body px-0 pt-0 pl-sm-3 pr-sm-3 pt-sm-3 pb-3">'
                f'<div class="flipnote-options mt-3"><div class="flipnote-title-name mx-auto os-title"><h1 class="entry-title mx-auto text-center"> {esc(title)} </h1></div>'
                f'<div>{text}<div class="flipnote-badges">{badges}</div></div></div><div id="sudomemo-star" class="pl-3 pt-3">{self.star_line(row["id"], row) or "No stars yet"}</div>{tree}</div></div>')

    def comment_body(self, row) -> str:
        reply = (f'<div class="comment-reply-indicator"><i aria-hidden="true" class="fas fa-reply"></i> Replying to <strong>{esc(row["reply_to"])}</strong></div>' if row["reply_to"] else "")
        text = clean_html(row["text"], self.link)
        drawing = self.library.href(self.library.comment_file(row["id"])) if row["drawn"] else ""
        picture = f'<img src="{drawing}" alt="{esc(row["drawn_alt"])}" title="{esc(row["drawn_alt"])}">' if drawing else (
            f'<p class="os-quiet">{esc(row["drawn_alt"] or "Drawn comment")} (picture not saved)</p>' if row["drawn"] else "")
        words = f'<div class="comment-text d-block text-break">{text}</div>' if text else ""
        return f'<div class="comment-container">{reply}{words}{picture}</div>'

    def comments(self, row) -> str:
        popular = self.args.get("sort") == "popular"
        total = self.db.execute("SELECT COUNT(*) FROM comments WHERE flipnote=?", (row["id"],)).fetchone()[0]
        page, pages = self.page_number(total, 50)
        rows = self.db.execute(f"SELECT * FROM comments WHERE flipnote=? ORDER BY pinned DESC, {'stars DESC, ' if popular else ''}at DESC, id DESC LIMIT 50 OFFSET ?",
                               (row["id"], (page - 1) * 50)).fetchall()
        items = ""
        for comment in rows:
            gone = (' <span class="os-quiet">(no longer on Sudomemo)</span>'
                    if (comment["archived_at"] or "") < (row["comments_at"] or "") else "")
            portrait = self.person(comment["fsid"], comment["name"], "theme-link comment-user-avatar",
                                   f'<img src="{self.avatar(comment["fsid"], comment["avatar"])}" class="thumb" alt="">', add=False)
            author = self.person(comment["fsid"], comment["name"], body=f'<span class="name">{esc(comment["name"])}</span>')
            when = (comment["at"] or "").replace("T", " ")
            stars = self.star_line(f"c{comment['id']}", comment)
            pinned, pin = (" pinned-comment", ' <i role="img" aria-label="Pinned comment" class="fas fa-thumbtack pinned-indicator" title="Pinned comment"></i>') if comment["pinned"] else ("", "")
            items += (f'<li class="comment comment-two-column{pinned}" id="comment-{comment["id"]}"><div class="comment-header"><div class="comment-body">'
                      f'<div class="comment-user-info">{portrait}<div class="comment-user-meta">{author}'
                      f'<span class="d-block my-1">{self.user_title(comment)}</span>'
                      f'<div class="comment-timestamp"><span title="{esc(when)}">{esc(when[:16])}</span></div>'
                      f'<div class="comment-id"><span>({comment["id"]}){gone}</span><span class="action-options">{pin}</span></div></div></div>'
                      f'<div class="comment-content-column"><div class="comment-content">{self.comment_body(comment)}'
                      f'<div class="os-comment-stars">{stars}</div></div></div></div></div></li>')
        sorts = (f'<div class="d-flex justify-content-end align-items-center my-2 os-gap"><a class="theme-link{"" if popular else " font-weight-bold"}" href="{esc(self.url(sort=""))}">Latest</a>'
                 f'<span>•</span><a class="theme-link{" font-weight-bold" if popular else ""}" href="{esc(self.url(sort="popular"))}">Popular</a></div>' if total > 1 else "")
        inside = f'{sorts}<ul class="commentlist mt-2">{items}</ul>{self.pager(page, pages, "float-right")}' if items else '<p class="os-empty">No comments.</p>'
        unread = self.unread_comments(row, total)
        inside = (f'<div id="os-comments" data-flipnote="{row["id"]}">{unread}</div>' if unread else "") + inside
        return card(f"Comments ({total:,})", inside, "fas fa-fw fa-comments", "panel-header-comments", "mb-sm-3 watch-comments-card", "d-flex flex-column p-2")

    def unread_comments(self, row, total: int, following: str = "") -> str:
        """What is missing of a long comment list, whether it is being read, and a button to pause or to resume that."""
        marks = [mark for mark in (row["comment_page"], row["star_page"]) if mark]
        if not marks:
            return ""
        size = max(total, row["comments"] or 0)
        what = (f"{count(total)} of {count(size)} comments are saved." if row["comment_page"]
                else "Who gave stars to the other comments is not saved yet.")
        job = self.db.execute("SELECT state FROM queue WHERE kind='comments' AND target='' AND state IN ('waiting', 'running', 'paused')").fetchone()
        if marks[0] > 0 and job and job["state"] != "paused":
            live = next((live for live in self.app.worker.running() if live["kind"] == "comments"), {})
            rest = self.app.worker.resting()
            text = ("The others are read when it is their turn." if live.get("about") != row["id"]
                    else f"{esc(rest[1])}. This goes on by itself {esc(clock(rest[0]))}." if rest else "The others are being read now.")
            look, button, wanted = "fa-pause", "Pause", "no"
        else:
            text = f"Paused. The others take {reading_time(size - total)} to read." if row["comment_page"] else "Paused."
            look, button, wanted = "fa-play", "Resume", "yes"
        return (f'<form method="post" action="/archive/comments" class="os-more">{self.token(following or self.here())}<input type="hidden" name="flipnote" value="{row["id"]}">'
                f'<input type="hidden" name="wanted" value="{wanted}">{icon("fas fa-fw fa-comments")} {what} {text} <button class="ugobtn">{icon("fas fa-fw " + look)} {button}</button></form>')

    def comment_state(self, flipnote: str) -> str:
        """The same for a page that is open already."""
        row = self.db.execute("SELECT id, comments, comment_page, star_page FROM flipnotes WHERE id=?", (flipnote,)).fetchone()
        saved = self.db.execute("SELECT COUNT(*) FROM comments WHERE flipnote=?", (flipnote,)).fetchone()[0]
        return (self.unread_comments(row, saved, f"/watch/{flipnote}") if row else "") or (
            f'<div class="os-more">{icon("fas fa-fw fa-check")} All {count(saved)} comments are saved. <a class="theme-link" href="/watch/{flipnote}">Show them</a></div>')

    def watch_playlist(self, row) -> str:
        """The playlist a Flipnote was opened from, the way Sudomemo shows it beside the player."""
        playlist = self.args.get("playlist", "")
        found = self.db.execute("SELECT l.*, p.name AS owner FROM playlists l LEFT JOIN people p ON p.fsid=l.fsid WHERE l.id=?", (playlist,)).fetchone()
        tiles = [tile for tile in loads(found["items"], []) if FLIPNOTE.fullmatch(str(tile.get("id") or ""))] if found else []
        place = next((position for position, tile in enumerate(tiles) if tile["id"] == row["id"]), -1)
        if place < 0:
            return ""
        first = max(0, place - 100)
        near = tiles[first:place + 101]
        here = {item[0] for item in self.db.execute(f"SELECT id FROM flipnotes WHERE id IN ({', '.join('?' * len(near))})", [tile["id"] for tile in near])}
        lines, following = "", ""
        for position, tile in enumerate(near, first):
            flipnote, fsid, query = tile["id"], str(tile.get("fsid") or ""), f"?playlist={playlist}"
            address = f' data-href="/watch/{flipnote}{query}"' if flipnote in here else ""
            following = following or (f"/watch/{flipnote}{query}" if address and position > place else "")
            lines += (f'<div class="playlist-flipnote"{address}{" id=playlist-current" if position == place else ""}><img class="playlist-flipnote-thumb" src="{self.thumb(fsid, flipnote)}" alt="" loading="lazy"'
                      f'{self.preview({"fsid": fsid, "id": flipnote, "mp4": bool(address) and FSID.fullmatch(fsid)})}><div class="playlist-flipnote-info"><span class="playlist-flipnote-title">'
                      f'{self.anchor(f"/watch/{flipnote}", esc(tile.get("title") or flipnote), query=query)}</span>'
                      f'{self.person(fsid, str(tile.get("name") or ""), "playlist-flipnote-author theme-link", "by " + esc(tile.get("name") or fsid), add=False)}</div>'
                      f'<span class="playlist-flipnote-index">{position + 1}</span></div>')
        owner = self.person(found["fsid"], found["owner"] or found["fsid"])
        return (f'<div class="card panel-common mb-sm-3"><div class="card-header theme-panel-title"><span class="card-title">{icon("fa fa-fw fa-list-ul")} <a class="theme-link os-on-title" href="/playlist/{playlist}">'
                f'{esc(found["name"])}</a></span></div><div class="card-body theme-panel-body p-3"><div class="playlist-info-container">{owner} • {place + 1}/{len(tiles)}</div>'
                f'<div class="playlist-autoplay-container"><div class="playlist-autoplay-toggle" id="autoplay-toggle" role="switch" aria-checked="false" tabindex="0" data-following="{esc(following)}">'
                '<div class="autoplay-icon"><i aria-hidden="true" class="fas fa-play-circle"></i></div><span class="autoplay-text">Autoplay</span><div class="autoplay-switch"><div class="autoplay-switch-track">'
                f'<div class="autoplay-switch-thumb"></div></div></div></div></div><div id="playlist-flipnotes" class="playlist-flipnotes-container">{lines}</div></div></div>')

    def watch_next(self, row) -> str:
        """More from the same creator, then from the same channel."""
        picked, seen = [], {row["id"]}
        for where, inputs, order, amount in (
                ("f.fsid=? AND f.uploaded<?", (row["fsid"], row["uploaded"] or ""), "f.uploaded DESC", 4),
                ("f.fsid=? AND f.uploaded>?", (row["fsid"], row["uploaded"] or ""), "f.uploaded", 4),
                ("f.channel=? AND f.channel!='' AND f.fsid!=?", (row["channel"] or "", row["fsid"]), "f.stars DESC", 6),
                ("f.fsid!=?", (row["fsid"],), "f.hot DESC", 4)):
            for item in self.db.execute(f"{self._TILE_SQL} WHERE {where} ORDER BY {order} LIMIT ?", (*inputs, amount)).fetchall():
                if item["id"] not in seen:
                    seen.add(item["id"])
                    picked.append(item)
        items = ""
        for item in picked[:14]:
            stars = "".join(f'<img src="{image}" alt="{color} star" class="star-icon os-mini-star">' for color in reversed(STAR_COLORS) if item[color]
                            for image in [self.site_image(f"/theatre_assets/images/star/star_{color}.png")] if image)
            title, name = self.names(item)
            items += (f'<li class="recommended-item"><a class="thumbnail-link" href="/watch/{item["id"]}"><img src="{self.thumb(item["fsid"], item["id"])}" alt="" loading="lazy" '
                      f'class="rec-thumbnail"{self.preview(item)}></a><div class="recommended-info"><a href="/watch/{item["id"]}" class="rec-title theme-link">{esc(title)}</a>'
                      f'<div class="rec-meta d-flex">{esc(site_time(item["uploaded"], False))} • {count(item["plays"])} plays • <div class="rec-stars">{stars}</div></div>'
                      f'<div class="rec-creator">by {self.person(item["fsid"], name, "rec-username theme-link", add=False)}</div></div></li>')
        return card("Watch Next", f'<ul class="recommended-feed-list">{items}</ul>', "sf sf--fw sf--flipnote-frog", body_class="recommended-feed") if items else ""

    def genealogy(self, flipnote: str) -> tuple[int, str]:
        members = {row["id"]: row for row in self.db.execute("SELECT * FROM family")}
        if flipnote not in members:
            return self.missing("No genealogy was saved for this Flipnote.", f"/watch/{flipnote}/genealogy")
        root, visited = flipnote, set()
        while members[root]["parent"] in members and root not in visited:
            visited.add(root)
            root = members[root]["parent"]
        children: dict[str, list] = {}
        for row in members.values():
            if row["parent"]:
                children.setdefault(row["parent"], []).append(row["id"])
        lines, stack, shown = [], [(root, 0)], set()
        while stack:
            item, depth = stack.pop()
            if item in shown:
                continue
            shown.add(item)
            row = members[item]
            name = "This Flipnote is not on Sudomemo" if row["missing"] else esc(row["title"] or item)
            label = name if row["missing"] else self.anchor(f"/watch/{item}", name)
            by = "" if row["missing"] else f" by {self.person(row['fsid'], row['name'])} <small>{esc(site_time(row['uploaded'], False))}</small>"
            picture = f'<img class="rec-thumbnail" src="{self.thumb(row["fsid"], item)}" alt="">' if not row["missing"] else ""
            here = ' class="os-here"' if item == flipnote else ""
            lines.append(f'<li style="margin-left:{min(depth, 12) * 24}px"{here}>{picture}<span>{label}{by}</span></li>')
            stack.extend((child, depth + 1) for child in sorted(children.get(item, []), key=lambda key: members[key]["uploaded"] or "", reverse=True))
        left, saved = len(self.library.unsaved_family("flipnote", flipnote)), self.library.saved()
        here = f"{plural(len(shown), 'Flipnote')} in this genealogy, {count(len(shown & saved))} of them saved here."
        if self.db.execute("SELECT 1 FROM queue WHERE kind='family' AND target=? AND state IN ('waiting', 'running', 'paused')", (f"flipnote:{flipnote}",)).fetchone():
            here += ' The others are on the list. <a class="theme-link" href="/library">See the progress</a>'
        elif left:
            here += " " + self.start_button("family", f"flipnote:{flipnote}", f"Save the {'other one' if left == 1 else f'other {left:,}'} ({effort(left)})", "fas fa-fw fa-sitemap", "all")
        tree = (f'<p><a class="ugobtn" href="/watch/{flipnote}">← Back to the Flipnote</a></p><p>{here}</p><ul class="os-family">{"".join(lines)}</ul>')
        body = f'<div class="row pt-sm-1"><div class="col-md-12 px-0">{card("Genealogy", tree, "fas fa-fw fa-sitemap", extra="mb-3")}</div></div>'
        return 200, self.layout("browse", "Genealogy", body, self.stamp(f"Archived on {esc(shown_time(members[flipnote]['seen_at']))}."))

    # channels --------------------------------------------------------------

    def categories(self) -> tuple[int, str]:
        names = self.app.categories()
        cells = {}
        for key, name in names.items():
            picture = self.site_image(f"/theatre_assets/images/categories/index/category_button_inner_{key}.png")
            inner = f'<img alt="{key}ch" class="mx-auto" src="{picture}">' if picture else f"{key}ch"
            wide = ' hero-cell-wide" colspan="2' if key == 8 else ""
            cells[key] = (f'<td class="hero-cell{wide}" id="category-{key}"><a href="/categories/{key}" title="{esc(name)}"><span class="channel-name">{esc(name)}</span>'
                          f'<span class="channel-number">{inner}</span></a></td>')
        keys = list(cells)
        grid = "".join(f"<tr>{''.join(cells[key] for key in keys[start:start + 3])}</tr>" for start in range(0, len(keys), 3))
        boxes = ""
        for key, name in names.items():
            channels = self.db.execute("SELECT ch.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.channel=ch.id) AS saved FROM channels ch WHERE ch.category=? "
                                       "ORDER BY saved DESC, position LIMIT 6", (key,)).fetchall()
            menu = "".join(f'<a href="/channel/{row["id"]}"><img alt="" class="channel-icon channel-icon-sm" src="{self.channel_icon(row["id"])}">'
                           f'<span> {esc(row["name"])}{saved_here(row["saved"])} </span></a>' for row in channels)
            boxes += (f'<article class="cat-box channel-card"><div class="head"><h3 class="title"><a href="/categories/{key}">{esc(name)}</a></h3>'
                      f'<nav class="subnav" aria-label="{esc(name)} channels">{menu}</nav></div><div class="category-thumbs">{self.thumbs("ch.category=?", key, 6)}</div></article>')
        busiest = self.db.execute("SELECT ch.id, ch.name, COUNT(*) AS saved FROM flipnotes f JOIN channels ch ON ch.id=f.channel GROUP BY ch.id ORDER BY saved DESC LIMIT 10").fetchall()
        ranking = "".join(f'<div class="ranking-item"><div class="rank-badge rank-{min(place, 5)}">{place}</div><div class="ranking-thumb"><img src="{self.channel_icon(row["id"])}" alt="" class="channel-icon"></div>'
                          f'<div class="ranking-body"><a href="/channel/{row["id"]}" class="title">{esc(row["name"])}</a><div class="meta"><i aria-hidden="true" class="fa fa-upload"></i><span>{count(row["saved"])} in this library</span></div></div></div>'
                          for place, row in enumerate(busiest, 1))
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 px-0"><div class="layout"><main><div class="mb-3"><div class="channels-hero"><div class="hero-box flex-column flex-xl-row">'
                f'<div class="hero-caption"><span class="hero-title">Channels</span><p class="about-channel hero-description">Every channel on Sudomemo when the list was archived. Numbers count the Flipnotes in this library.</p></div>'
                f'<table class="hero-grid"><tbody>{grid}</tbody></table></div></div></div><div class="card panel-header-only mb-3"><div class="card-header theme-panel-title channels-by-category-header">'
                f'<span class="card-title"><i aria-hidden="true" class="fa fa-fw fa-shapes"></i> Channels by category </span></div></div><section class="category-grid">{boxes}</section></main>'
                f'<aside class="sidebar"><section class="widget ranking"><div class="head ranking-header"><span class="heading-text">Most used here</span></div><div class="ranking list os-ranking-list">{ranking}</div></section></aside></div></div></div>')
        at = self.library.meta("directory_at")
        return 200, self.layout("categories", "Channels", body, self.stamp(f"The channel list was archived on <b>{esc(shown_time(at))}</b>.") if at else "")

    def thumbs(self, where: str, value, amount: int) -> str:
        rows = self.db.execute(f"SELECT f.id, f.fsid, f.title, f.mp4 FROM flipnotes f JOIN channels ch ON ch.id=f.channel WHERE {where} ORDER BY f.hot DESC, f.id LIMIT ?",
                               (value, amount)).fetchall()
        return "".join(f'<div class="thumb"><a href="/watch/{row["id"]}"><img src="{self.thumb(row["fsid"], row["id"])}" alt="{esc(row["title"])}" title="{esc(row["title"])}" loading="lazy"'
                       f'{self.preview(row)}></a></div>' for row in rows)

    def add_channel(self, channel: str, name: str) -> str:
        """The small + next to a channel."""
        return (f'<button type="submit" form="os-add" name="fsid" value="/channel/{esc(channel)}" class="os-add" title="Archive the channel {esc(name)}" '
                f'aria-label="Archive the channel {esc(name)}"><i aria-hidden="true" class="fas fa-fw fa-plus"></i></button>')

    def category(self, category: int) -> tuple[int, str]:
        names = self.app.categories()
        if category not in names:
            return self.missing("There is no such category.", f"/categories/{category}")
        rows = self.db.execute("SELECT ch.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.channel=ch.id) AS saved FROM channels ch WHERE ch.category=? ORDER BY saved=0, position, name",
                               (category,)).fetchall()
        cards = "".join(
            f'<div class="channel-card"><div class="header"><h3 class="title"><img src="{self.channel_icon(row["id"])}" alt="" class="channel-icon channel-icon-md">'
            f'<a href="/channel/{row["id"]}"> {esc(row["name"])} </a>{self.add_channel(row["id"], row["name"])}</h3><div class="stats"><div class="stat" title="Flipnotes in this library"><i aria-hidden="true" class="fas fa-archive"></i><span>{count(row["saved"])}</span></div></div></div>'
            f'<div class="description"> {esc(row["description"])} </div><div class="category-page-thumbs">{self.thumbs("ch.id=?", row["id"], 6)}</div></div>' for row in rows)
        total = sum(row["saved"] for row in rows)
        keep = self.save_section(category, names[category], rows)
        more = f'<p><a class="ugobtn" href="/browse/recent?category={category}">All {plural(total, "Flipnote")} in {esc(names[category])}</a></p>' if total else ""
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 px-0"><div class="category-header"><h1>{esc(names[category])}</h1><div class="breadcrumb"><a href="/categories/">Categories</a>'
                f'<i aria-hidden="true" class="fa fa-chevron-right"></i> {esc(names[category])} </div></div>{keep}{more}<div class="channels-grid">{cards}</div></div></div>')
        at = max((row["archived_at"] or "" for row in rows), default="")
        return 200, self.layout("categories", names[category], body, self.stamp(f"This list was archived on <b>{esc(shown_time(at))}</b>.") if at else "")

    def save_section(self, category: int, name: str, rows) -> str:
        """A button for all channels of a category."""
        if self.db.execute("SELECT 1 FROM queue WHERE kind='section' AND target=? AND state IN ('waiting', 'running', 'paused', 'asking')", (str(category),)).fetchone():
            text, button = "This category is on the list of things to archive.", '<a class="ugobtn" href="/library">See the progress</a>'
        else:
            at, done = self.library.meta(f"section:{category}"), sum(row["read_page"] == 0 for row in rows)
            text = (f"All channels of this category were saved on {esc(shown_time(at))}." if at
                    else "Save every channel of this category, with all their Flipnotes. You hear how much that is before it starts.")
            if category == WEEKLY and not at:
                text += " Also the Weekly Topics of earlier years, which Sudomemo's own channel list leaves out."
            if done and not at:
                text += f" {plural(done, 'channel')} {'is' if done == 1 else 'are'} saved so far."
            button = self.picker("section", str(category), "Look for new ones" if at else f"Archive all {name}", "fas fa-fw fa-sync-alt" if at else "fas fa-fw fa-layer-group")
        return card("Archive", f'<p class="mb-2">{text}</p>{button}', "fas fa-fw fa-archive", extra="mb-3", body_class="p-2")

    def channel(self, channel: str) -> tuple[int, str]:
        row = self.db.execute("SELECT * FROM channels WHERE id=?", (channel,)).fetchone()
        if not row:
            return self.missing("This channel is not in the library.", f"/channel/{channel}")
        sort = self.sort("recent")
        self.args.pop("channel", None)
        where, inputs = self.wanted(("f.channel=?",), (channel,))
        total, grid, pager = self.flipnotes(sort, where, inputs)
        tabs = "".join(f'<a class="ugobtn{" ugobtn-current" if key == sort else ""}" href="{esc(self.url(sort=key))}">{text}</a>'
                       for key, text in (("recent", "Latest"), ("popular", "Popular"), ("hot", "Hot")))
        names = self.app.categories()
        saved = self.db.execute("SELECT COUNT(*) FROM flipnotes WHERE channel=?", (channel,)).fetchone()[0]
        facts = [("fas fa-fw fa-archive", "In this library", count(saved))]
        if row["flipnotes"]:
            facts.append(("fas fa-fw fa-film-alt", "On Sudomemo", count(row["flipnotes"])))
        if row["permissions"]:
            facts.append(("fas fa-fw fa-users", "Permissions", esc(row["permissions"])))
        if row["category"] in names:
            facts.append(("fas fa-fw fa-cubes", "Category", f'<a class="theme-link" href="/categories/{row["category"]}">{esc(names[row["category"]])}</a>'))
        if row["favorites"] is not None:
            facts.append(("fas fa-fw fa-heart", "Favorite of", f"{count(row['favorites'])} user(s)"))
        head = (f'<div class="mb-2 os-channel-head"><img src="{self.channel_icon(channel)}" alt=""><span>{esc(row["description"])}</span></div>'
                f'<div class="d-flex flex-wrap align-items-center justify-content-between"><div class="ugobtn-group">{tabs}</div>{pager}</div>'
                + self.filters(f"/channel/{channel}", sort, ("f.channel=?",), (channel,), ("channel", "category")))
        body = (f'<div class="row"><div class="col-md-12 px-0">{card(esc(row["name"]), head, "sf sf--channels sf-header", extra="mb-3", body_class="p-2")}</div></div>'
                f'<div class="row"><div class="col-md-12 col-lg-8 px-0 mb-3">{grid}{pager}</div><div class="col-md-12 col-lg-4 px-0 pl-lg-3">'
                f'{self.save_channel(row, saved)}{self.info(facts)}</div></div>')
        return 200, self.layout("browse", row["name"], body, self.stamp(f"This channel's details were archived on <b>{esc(shown_time(row['archived_at']))}</b>." if row["archived_at"]
                                                                     else "Only this channel's name and description are known so far."))

    def news(self) -> tuple[int, str]:
        """The list of news articles, as on Sudomemo."""
        where, inputs = ["1"], []
        kind, year = self.args.get("kind", ""), self.args.get("year", "")
        for column, value, sql in (("kind", kind, "kind=?"), ("year", year, "substr(published, 1, 4)=?")):
            if value:
                where.append(sql)
                inputs.append(value)
        for word in fold(self.args.get("find", "")).split():
            where.append("fold LIKE ? ESCAPE '\\'")
            inputs.append(like(word))
        found = " AND ".join(where)
        total = self.db.execute(f"SELECT COUNT(*) FROM news WHERE {found}", inputs).fetchone()[0]
        page, pages = self.page_number(total, 10)
        items = ""
        for row in self.db.execute(f"SELECT * FROM news WHERE {found} ORDER BY published DESC, id LIMIT 10 OFFSET ?", [*inputs, (page - 1) * 10]).fetchall():
            banner = self.library.href(self.library.news_file(row["banner"])) if row["banner"] else ""
            picture = f'<div><img src="{banner}" alt=""></div>' if banner else ""
            items += (f'<li class="news flex-column flex-sm-row m-2">{picture}<div class="px-0 px-sm-2 mx-0 mx-sm-2 mt-3 mt-sm-0 mb-1"><h2 class="h5 my-0">'
                      f'<a class="theme-link" href="/news/{row["id"]}.htm">{esc(row["title"])}</a></h2><span class="article-date">{esc(self.day(row["published"]))}</span>'
                      f'<span><i>{esc(row["summary"])}</i></span></div></li>')
        everything = self.db.execute("SELECT COUNT(*), COUNT(archived_at) FROM news").fetchone()
        menus = ""
        if everything[0]:
            kinds = self.db.execute("SELECT kind, COUNT(*) FROM news WHERE COALESCE(kind, '')!='' GROUP BY kind ORDER BY 2 DESC").fetchall()
            years = self.db.execute("SELECT substr(published, 1, 4), COUNT(*) FROM news WHERE COALESCE(published, '')!='' GROUP BY 1 ORDER BY 1 DESC").fetchall()
            menus = (f'<form method="get" action="/news/" class="os-filters px-2">{self.dropdown("kind", [("", "All news")] + [(row[0], f"{row[0]} ({row[1]})") for row in kinds], kind, "Kind")}'
                     f'{self.dropdown("year", [("", "Any year")] + [(row[0], f"{row[0]} ({row[1]})") for row in years], year, "Year")}'
                     f'<input type="search" name="find" class="os-input os-find" value="{esc(self.args.get("find", ""))}" placeholder="Words in the news" aria-label="Words in the news"></form>')
        empty = '<p class="os-empty">No news here yet.</p>' if not everything[0] else '<p class="os-empty">No article matches that.</p>'
        listing = f'<ul id="sudomemo-news-list" class="d-flex flex-column">{items}</ul>' if items else empty
        body = (f'<div class="row pt-sm-1 page-inner"><div class="col-12 px-0">{self.save_news(*everything)}<div class="card panel-common mb-3"><div class="card-header theme-panel-title panel-header-news"><span class="card-title">'
                f'<i aria-hidden="true" class="fas fa-newspaper"></i> Sudomemo News</span></div><div class="card-body theme-panel-body p-2">{menus}{listing}</div></div>{self.search_pager(page, pages)}</div></div>')
        at = self.library.meta("news_listed")
        return 200, self.layout("news", "News", body, self.stamp(f"The list of news was archived on <b>{esc(shown_time(at))}</b>.") if at else "")

    @staticmethod
    def day(value) -> str:
        """'Sunday, December 20, 2026'."""
        moment = parse_time(value)
        return f"{moment:%A, %B} {moment.day}, {moment.year}" if moment else ""

    def save_news(self, listed: int, read: int) -> str:
        """How much of the news is here, and buttons for the rest."""
        if self.db.execute("SELECT 1 FROM queue WHERE kind='news' AND target='' AND state IN ('waiting', 'running', 'paused')").fetchone():
            text, buttons = f"The news is being archived; {count(read)} of {count(listed)} articles are here.", '<a class="ugobtn" href="/library">See the progress</a>'
        elif not read:
            text = "Save every article of Sudomemo's news since 2014, with pictures. That is about 600 articles and takes around 20 minutes."
            buttons = self.start_button("news", "", "Archive all news", "fas fa-fw fa-newspaper")
        else:
            left, missing = len(self.library.unsaved_news()), listed - read
            text = f"{plural(read, 'article')} {'is' if read == 1 else 'are'} here." + (f" {count(missing)} more are known but not read yet." if missing else "")
            buttons = self.start_button("news", "", "Look for new ones" if not missing else "Read the rest", "fas fa-fw fa-sync-alt")
            if left:
                text += f" {plural(left, 'Flipnote')} shown in the news {'is' if left == 1 else 'are'} not saved yet ({effort(left)})."
                buttons += " " + self.picker("news", "", "Save those Flipnotes too", "fas fa-fw fa-film-alt", "notes")
        return card("Archive", f'<p class="mb-2">{text}</p>{buttons}', "fas fa-fw fa-archive", extra="mb-3", body_class="p-2")

    def news_article(self, article: str) -> tuple[int, str]:
        """One news article."""
        row = self.db.execute("SELECT * FROM news WHERE id=?", (article,)).fetchone()
        if row is None:
            return self.missing("This news article is not in the library.", f"/news/{article}.htm")
        frog = '<i class="sf sf--flipnote-frog news-article-heading-frog" aria-hidden="true"></i>'
        filed = f'<span aria-hidden="true">·</span><span>Filed under <strong>{esc(row["kind"])}</strong></span>' if row["kind"] else ""
        if row["archived_at"]:
            content = self.article_body(parse_html(row["body"] or ""), {str(note.get("id")): note for note in loads(row["notes"], [])})
            stamp = f"This article was archived on <b>{esc(shown_time(row['archived_at']))}</b>. {self.start_button('news', article, 'Update', 'fas fa-fw fa-sync-alt', following=self.here())}"
            left = len(self.library.unsaved_news(article))
            if left:
                stamp += " " + self.picker("news", article, f"Save its {plural(left, 'missing Flipnote')}", "fas fa-fw fa-film-alt", "notes", self.here())
        else:
            content = f'<p>{esc(row["summary"])}</p><p>{self.start_button("news", article, "Read this article")} {self.elsewhere(f"/news/{article}.htm")}</p>'
            stamp = "Only the title and summary of this article are here so far."
        near = {}
        for key, sign, order in (("Older", "<", "DESC"), ("Newer", ">", "ASC")):
            near[key] = self.db.execute(f"SELECT id, title FROM news WHERE (published, id){sign}(?, ?) ORDER BY published {order}, id {order} LIMIT 1", (row["published"], article)).fetchone()
        steps = "".join(f'<a class="ugobtn" href="/news/{found["id"]}.htm" title="{esc(found["title"])}">{text}</a>' if found else "<span></span>"
                        for found, text in ((near["Newer"], "← Newer"), (near["Older"], "Older →")))
        when = parse_time(row["published"])
        date = f'<time datetime="{esc(row["published"])}">{when:%B} {when.day}, {when.year}</time>' if when else ""
        body = (f'<main class="news-article-layout"><div class="news-article-shell"><header class="news-article-header"><h1>{frog}{esc(row["title"])}</h1>'
                f'<p class="news-article-meta">{date}{filed}</p></header><article class="news-article-content">{content}</article>'
                f'<nav class="os-spread mt-4" aria-label="Other articles">{steps}</nav><p class="mt-3 mb-0"><a class="theme-link" href="/news/">All news</a></p></div></main>')
        return 200, self.layout("news", row["title"], body, self.stamp(stamp))

    _ARTICLE_TAGS = {"p", "br", "hr", "b", "strong", "i", "em", "u", "s", "small", "sub", "sup", "ul", "ol", "li", "blockquote", "code", "pre", "span", "div",
                     "h1", "h2", "h3", "h4", "h5", "h6", "table", "thead", "tbody", "tr", "td", "th", "figure", "figcaption", "del", "center"}

    def article_body(self, root: Node, notes: dict) -> str:
        """An article's own markup with only harmless parts of it left. Flipnotes play from this library."""
        def classes(node) -> str:
            kept = [name for name in node.get("class").split() if re.fullmatch(r"(?:rich-|news-article-|fa|sf|text-|theme-link)[\w-]*", name)]
            return f' class="{" ".join(kept)}"' if kept else ""

        def write(node) -> str:
            if isinstance(node, str):
                return esc(node)
            if "rich-flipnote-embed" in node.get("class").split():
                shown = notes_in_article(node)
                if shown:
                    return self.embedded(shown[0]["id"], notes.get(shown[0]["id"]) or shown[0])
            if node.tag == "iframe":
                flipnote = id_in(r"/watch/embed/([0-9A-Za-z_]+)", node.get("src")).upper()
                if FLIPNOTE.fullmatch(flipnote):
                    return self.embedded(flipnote, notes.get(flipnote) or {})
                video = id_in(r"youtube(?:-nocookie)?\.com/embed/([\w-]{6,20})", node.get("src"))
                address, _external = web_link(f"https://www.youtube.com/watch?v={video}" if video else node.get("src"))
                return self.elsewhere_card(address, node.get("title") or ("Video on YouTube" if video else "Something from another website")) if address else ""
            if node.tag == "img":
                if not node.get("src"):
                    return ""
                channel = next((up for up in ancestors(node) if "rich-channel-card" in up.get("class").split()), None)
                if channel is not None:
                    return f'<img src="{self.channel_icon(id_in(r"/channel/([0-9]+)", channel.get("href")) or "0")}" alt="" width="64" height="64">'
                address = absolute(node.get("src"))
                here = self.library.href(self.library.news_file(address)) if web_link(address)[0] else ""
                if here:
                    return f'<img src="{here}" alt="{esc(node.get("alt"))}"{classes(node)} loading="lazy">'
                inside = any(up.tag == "a" for up in ancestors(node))
                return "" if inside or not web_link(address)[0] else self.elsewhere_card(address, node.get("alt") or "A picture that is not in this library")
            if node.tag in _DROP_TAGS or node.tag == "sudo-star" or "rich-player-actions" in node.get("class").split():
                return ""
            inside = "".join(write(child) for child in node.nodes)
            if node.tag in ("br", "hr"):
                return f"<{node.tag}>"
            if node.tag == "a":
                target, external = self.link(node.get("href"))
                if not target or "/cdn-cgi/" in target:  # an e-mail address that Cloudflare hides
                    return inside
                extra = ' target="_blank" rel="noopener noreferrer"' if external else ""
                fsid = fsid_in(target) if external and "/user/" in target and urllib.parse.urlsplit(target).netloc in HOSTS else ""
                return f'<a{classes(node) or " class=theme-link"} href="{esc(target)}"{extra}>{inside}</a>' + (self.add_button(fsid) if fsid else "")
            return f"<{node.tag}{classes(node)}>{inside}</{node.tag}>" if node.tag in self._ARTICLE_TAGS else inside
        return "".join(write(node) for node in root.nodes)

    @staticmethod
    def elsewhere_card(address: str, text: str) -> str:
        return (f'<p><a class="ugobtn" href="{esc(address)}" target="_blank" rel="noopener noreferrer">{icon("fas fa-fw fa-external-link-alt")} {esc(text)}</a></p>')

    def embedded(self, flipnote: str, note: dict) -> str:
        """A Flipnote inside a news article."""
        row = self.db.execute(f"{self._TILE_SQL} WHERE f.id=?", (flipnote,)).fetchone()
        video = self.video(row) if row else ""
        fsid = str(note.get("fsid") or "")
        if row:
            title, name = self.names(row)
            by = self.person(row["fsid"], name)
        else:
            title, by = str(note.get("title") or flipnote), ""
        frame = video or self.anchor(f"/watch/{flipnote}", f'<img src="{self.thumb(row["fsid"] if row else fsid, flipnote)}" alt="{esc(title)}" class="os-still">', "")
        add = "" if row and row["archived_at"] else (f'<button type="submit" form="os-add" name="fsid" value="/watch/{esc(flipnote)}" class="os-add" title="Archive this Flipnote" '
                                                     f'aria-label="Archive this Flipnote">{icon("fas fa-fw fa-plus")}</button>')
        return (f'<div class="rich-media-card rich-flipnote-embed"><div class="os-embed">{frame}</div><div class="rich-player-actions os-spread"><span>'
                f'{self.anchor(f"/watch/{flipnote}", esc(title))}{f" by {by}" if by else ""}{add}</span><span>{star_spans(row) if row else ""}</span></div></div>')

    def save_channel(self, row, saved: int) -> str:
        """How much of a channel is here, and buttons to get more of it."""
        channel, size = row["id"], row["flipnotes"]
        job = self.db.execute("SELECT state FROM queue WHERE kind='channel' AND target=? AND state IN ('waiting', 'running', 'paused', 'asking')", (channel,)).fetchone()
        if job:
            text, buttons = "This channel is on the list of things to archive.", '<a class="ugobtn" href="/library">See the progress</a>'
        elif row["read_page"] is None:
            text = ("Save the Flipnotes in this channel, whoever made them. A big channel is saved in parts, and you are asked first."
                    if size is None or size > PART else f"Save the {plural(size, 'Flipnote')} in this channel, whoever made them.")
            buttons = self.picker("channel", channel, "Archive this channel", "fas fa-fw fa-plus")
        elif row["read_page"]:
            text = f"{count(saved)} of {count(max(size or 0, saved))} Flipnotes are here."
            buttons = (self.start_button("channel", channel, f"The next {PART}", mode="part") + " "
                       + self.start_button("channel", channel, "Everything, in parts", "fas fa-fw fa-layer-group", "all"))
        else:
            when = f" on {esc(shown_time(row['read_at']))}" if row["read_at"] else ""
            text = f"Everything Sudomemo lists of this channel was saved{when}."
            buttons = self.picker("channel", channel, "Look for new ones", mode="all")
        if row["read_page"] is not None and not job:
            buttons += f' <a class="ugobtn" href="/library/remove/channel/{channel}">{icon("fas fa-fw fa-trash")} Remove</a>'
        return card("Archive", f'<p class="mb-2">{text}</p>{buttons}', "fas fa-fw fa-archive", body_class="p-2")

    @staticmethod
    def info(facts: list[tuple[str, str, str]]) -> str:
        rows = "".join(f'<tr><td><span class="flipnotes">{icon(look)} {label}</span></td><td class="flipnotes-data">{value}</td></tr>'
                       for look, label, value in facts if value)
        return card("Info", f'<table class="info channel-info-table mt-0"><tbody>{rows}</tbody></table>', "fas fa-info-circle", body_class="p-2")

    def playlist(self, playlist: str) -> tuple[int, str]:
        row = self.db.execute("SELECT * FROM playlists WHERE id=?", (playlist,)).fetchone()
        if not row:
            return self.missing("This playlist is not in the library.", f"/playlist/{playlist}")
        items = loads(row["items"], [])
        page, pages = self.page_number(len(items))
        start = (page - 1) * PAGE_SIZE
        tiles = [self.outside_tile(tile, position, f"?playlist={playlist}") for position, tile in enumerate(items[start:start + PAGE_SIZE], start + 1)]
        name = self.db.execute("SELECT name FROM people WHERE fsid=?", (row["fsid"],)).fetchone()
        left = len(self.library.unsaved(playlist=playlist))
        text = (f"{plural(left, 'Flipnote')} of this playlist {'is' if left == 1 else 'are'} not saved here yet ({effort(left)})." if left else "All its Flipnotes that can be saved are here.")
        button = self.picker("playlist", playlist, "Save the missing ones", "fas fa-fw fa-plus") if left else self.picker("playlist", playlist, "Update", following=self.here())
        keep = card("Archive", f'<p class="mb-2">{text}</p>{button}', "fas fa-fw fa-archive", body_class="p-2")
        facts = [("fas fa-fw fa-user", "Creator", self.person(row["fsid"], name[0] if name else row["fsid"])), ("fas fa-fw fa-film-alt", "Flipnotes", count(len(items))),
                 ("fas fa-fw fa-link", "Playlist ID", esc(row["short_id"])), ("fas fa-fw fa-upload", "Created", esc(site_time(row["created"]))),
                 ("fas fa-fw fa-pencil", "Modified", esc(site_time(row["modified"])))]
        about = f"<div>{esc(row['description'])}</div>{self.several('flipnote')}{self.pager(page, pages)}"
        body = (f'<div class="row"><div class="col-md-12 px-0">{card(esc(row["name"]), about, "fas fa-fw fa-list-ul", extra="mb-3", body_class="p-2")}</div></div>'
                f'<div class="row"><div class="col-md-12 col-lg-8 px-0 mb-3">{self.grid(tiles)}</div><div class="col-md-12 col-lg-4 px-0 pl-lg-3">'
                f'{keep}{self.info(facts)}</div></div>')
        return 200, self.layout("browse", row["name"], body, self.stamp(f"This playlist was archived on <b>{esc(shown_time(row['archived_at']))}</b>."))

    # searching --------------------------------------------------------------

    MODES = {"user": "Users", "movie": "Flipnotes", "channel": "Channels", "playlist": "Playlists", "song": "Songs",
             "songartist": "Song Artists", "news": "News Articles", "comment": "Comments"}

    def find(self, mode: str, query: str, limit: int, start: int = 0) -> tuple[int, list[str]]:
        """(how many match, the results of one page as HTML). Every word has to match; case, accents and fancy
        letters do not matter."""
        words = fold(query).split()
        whole = " ".join(words)
        patterns = [like(word) for word in words]

        def every(expression: str) -> str:
            return "(" + " AND ".join([f"{expression} LIKE ? ESCAPE '\\'"] * len(patterns)) + ")"

        def closeness(expression: str) -> str:
            """0 for an exact match, 1 when it starts with the words, 2 for the rest. Takes the inputs in ``near``."""
            return f"CASE WHEN {expression}=? THEN 0 WHEN {expression} LIKE ? ESCAPE '\\' THEN 1 ELSE 2 END AS closeness"

        near = [whole, like(whole)[1:]]

        def pages(select: str, inputs: list, order: str) -> tuple[int, list]:
            total = self.db.execute(f"SELECT COUNT(*) FROM ({select})", inputs).fetchone()[0]
            return total, self.db.execute(f"{select} ORDER BY {order} LIMIT ? OFFSET ?", [*inputs, limit, start]).fetchall()

        if mode == "user":
            name = "replace(COALESCE(p.fold, c.fold), ' ' || lower(e.fsid), '')"
            total, rows = pages(
                "SELECT e.fsid, COALESCE(c.name, p.name) AS name, COALESCE(NULLIF(c.avatar, ''), p.avatar) AS avatar, c.fsid AS here, "
                f"c.rank, c.stars, c.followers, c.listed, (SELECT COUNT(*) FROM flipnotes f WHERE f.fsid=e.fsid) AS saved, {closeness(name)} "
                "FROM (SELECT fsid FROM people UNION SELECT fsid FROM creators) e "
                "LEFT JOIN people p ON p.fsid=e.fsid LEFT JOIN creators c ON c.fsid=e.fsid "
                f"WHERE {every('p.fold')} OR {every('c.fold')}", near + patterns * 2,
                "closeness, here IS NULL, COALESCE(rank, 999999999), saved DESC, name")
            return total, [self.found_user(row) for row in rows]
        if mode == "movie":
            where, inputs = self.wanted((every("f.fold"),), tuple(patterns))
            sort = self.args.get("sort") if self.args.get("sort") in SORTS else ""
            select = self._TILE_SQL.replace("SELECT ", f"SELECT {closeness('lower(f.title)')}, ", 1) + f" WHERE {where}"
            total, rows = pages(select, near + inputs, (SORTS[sort][1] or "random()") if sort else "closeness, f.stars DESC, f.id")
            return total, [self.found_movie(row) for row in rows]
        if mode == "channel":
            total, rows = pages(f"SELECT ch.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.channel=ch.id) AS saved, {closeness('lower(ch.name)')} "
                                f"FROM channels ch WHERE {every('ch.fold')}", near + patterns, "closeness, saved DESC, name")
            return total, [self.found_channel(row) for row in rows]
        if mode == "playlist":
            total, rows = pages("SELECT l.*, COALESCE(p.name, l.fsid) AS owner FROM playlists l LEFT JOIN people p ON p.fsid=l.fsid "
                                f"WHERE {every('l.fold')}", patterns, "name")
            return total, [self.found_playlist(row) for row in rows]
        if mode == "song":
            if self.args.get("by") == "artist":
                where, inputs = "s.artist_fold=?", [whole]
            else:
                where, inputs = every("(s.fold || ' ' || s.artist_fold)"), patterns
            total, rows = pages(f"SELECT s.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.song=s.id) AS used FROM songs s WHERE {where}",
                                inputs, "used DESC, title")
            return total, [self.found_song(row) for row in rows]
        if mode == "songartist":
            total, rows = pages("SELECT MIN(artist) AS artist, artist_fold, COUNT(*) AS tracks FROM songs WHERE artist!='' AND "
                                f"{every('artist_fold')} GROUP BY artist_fold", patterns, "tracks DESC, artist")
            return total, [self.found_artist(row) for row in rows]
        if mode == "news":
            total, rows = pages(f"SELECT id, title, summary, kind, published, banner, {closeness('lower(title)')} FROM news WHERE {every('fold')}", near + patterns, "closeness, published DESC")
            return total, [self.found_news(row) for row in rows]
        total, rows = pages("SELECT c.*, f.title AS on_title, f.fsid AS owner FROM comments c LEFT JOIN flipnotes f ON f.id=c.flipnote "
                            f"WHERE {every('c.fold')}", patterns, "stars DESC, at DESC")
        return total, [self.found_comment(row) for row in rows]

    @staticmethod
    def article(mode: str, kind: str, body: str) -> str:
        return (f'<article class="search-result search-result--{mode} card panel-body-only">'
                f'<div class="card-body theme-panel-body search-{kind}__card-body">{body}</div></article>')

    def samples(self, where: str, value: str) -> str:
        rows = self.db.execute(f"SELECT f.id, f.fsid, f.title FROM flipnotes f WHERE {where} ORDER BY f.stars DESC, f.id LIMIT 3", (value,)).fetchall()
        items = "".join(f'<a class="search-samples__item search-samples__item--{place}" href="/watch/{row["id"]}" title="{esc(row["title"])}">'
                        f'<img src="{self.thumb(row["fsid"], row["id"])}" alt="{esc(row["title"])}" loading="lazy" class="search-samples__thumb"></a>'
                        for place, row in enumerate(rows, 1))
        return f'<div class="search-samples">{items}</div>' if items else ""

    def found_user(self, row) -> str:
        fsid, name = row["fsid"], row["name"] or row["fsid"]
        portrait = self.anchor(f"/user/{fsid}@DSi", f'<img class="search-user__avatar" src="{self.avatar(fsid, row["avatar"])}" alt="" loading="lazy">',
                               "search-user__avatar-link")
        if row["here"]:
            star = self.site_image("/theatre_assets/images/star/star_yellow.png")
            stats = (f'<li class="search-badge search-badge-stars" title="Stars"><img src="{star or BLANK}" alt="" class="search-star-icon">{count(row["stars"])}</li>'
                     f'<li class="search-badge search-badge-follows" title="Fans">{icon("fa fa-fw fa-heart")} {count(row["followers"])} </li>'
                     f'<li class="search-badge search-badge-flipnotes" title="Flipnotes">{icon("fas fa-fw fa-film-alt")} {count(row["listed"])} </li>')
            if row["rank"]:
                stats = f'<li class="search-badge" title="Rank when archived">{icon("fas fa-fw fa-crown")} {count(row["rank"])} </li>' + stats
        elif row["saved"]:
            stats = f'<li class="search-badge"><a class="theme-link" href="/browse/recent?by={fsid}">{plural(row["saved"], "Flipnote")} here</a></li>'
        else:
            stats = '<li class="search-badge">Not in this library yet</li>'
        samples = self.samples("f.fsid=?", fsid) if row["saved"] else ""
        return self.article("user", "user", (
            f'<div class="search-user__header">{portrait}<div class="search-user__identity"><h3 class="search-user__name h5 mb-1">{self.person(fsid, name)}</h3>'
            f'<ul class="search-user__stats mb-1">{stats}</ul></div></div><div class="search-user__samples">{samples}</div>'))

    def found_movie(self, row) -> str:
        title, name = self.names(row)
        moment = parse_time(row["uploaded"])
        when = f"{moment:%A, %B} {moment.day}, {moment.year} · " if moment else ""
        about = plain_text(row["description"])
        return self.article("movie", "movie", (
            f'<div class="search-movie__header"><a class="search-movie__thumb-link" href="/watch/{row["id"]}"><img class="search-movie__thumb" '
            f'src="{self.thumb(row["fsid"], row["id"])}" alt="" loading="lazy"{self.preview(row)}></a><div class="search-movie__identity"><h3 class="search-movie__title">'
            f'<a class="theme-link" href="/watch/{row["id"]}">{esc(title)}</a></h3><p class="search-movie__uploader"> by {self.person(row["fsid"], name)}</p><p class="search-movie__meta"> {when}'
            f'{plural(row["plays"] or 0, "play")} · {count(row["stars"])} ★</p><p class="search-movie__desc">{esc(about[:400])}</p></div></div>'))

    def found_channel(self, row) -> str:
        here = f'<span class="search-badge">{icon("fas fa-fw fa-archive")} {plural(row["saved"], "Flipnote")} here</span>'
        return self.article("channel", "channel", (
            f'<div class="search-channel__header"><a class="search-channel__icon-link" href="/channel/{row["id"]}" aria-hidden="true"><img class="search-channel__icon" '
            f'src="{self.channel_icon(row["id"])}" alt="" loading="lazy"></a><div class="search-channel__identity"><h3 class="search-channel__name">'
            f'<a class="theme-link" href="/channel/{row["id"]}">{esc(row["name"])}</a>{here}</h3><p class="search-channel__desc">{esc(row["description"])}</p></div></div>'))

    def found_news(self, row) -> str:
        banner = self.library.href(self.library.news_file(row["banner"])) if row["banner"] else ""
        kind = f'<span class="search-badge search-badge-featured"> {esc(row["kind"])} </span>' if row["kind"] else ""
        return self.article("news", "channel", (
            f'<div class="search-channel__header"><a class="search-channel__icon-link" href="/news/{row["id"]}.htm" aria-hidden="true"><img class="search-channel__icon" src="{banner or BLANK}" alt="" loading="lazy"></a>'
            f'<div class="search-channel__identity"><h3 class="search-channel__name"><a class="theme-link" href="/news/{row["id"]}.htm">{esc(row["title"])}</a>{kind}</h3>'
            f'<p class="search-channel__desc text-muted small mb-1"> {esc(self.day(row["published"]))} </p><p class="search-channel__desc">{esc(row["summary"])}</p></div></div>'))

    def found_playlist(self, row) -> str:
        return self.article("playlist", "channel", (
            f'<div class="search-channel__header"><a class="search-channel__icon-link" href="/playlist/{row["id"]}" aria-hidden="true"><span class="search-channel__icon '
            f'search-result__default-icon d-flex align-items-center justify-content-center"><i aria-hidden="true" class="fas fa-list-ul"></i></span></a><div class="search-channel__identity">'
            f'<h3 class="search-channel__name"><a class="theme-link" href="/playlist/{row["id"]}">{esc(row["name"])}</a><span class="search-badge">'
            f'<i aria-hidden="true" class="fa fa-fw fa-list-ul"></i> Playlist </span></h3><p class="search-channel__desc text-muted small mb-1"> by {self.person(row["fsid"], row["owner"])}</p>'
            f'<p class="search-channel__desc">{esc(row["description"])}</p></div></div>'))

    def found_song(self, row) -> str:
        by = " · ".join(esc(text) for text in (row["artist"], row["year"]) if text)
        return self.article("song", "song", (
            f'<div class="search-song__header"><div class="search-result__song-icon search-song__icon-wrap" aria-hidden="true"><i aria-hidden="true" class="fas fa-music"></i></div>'
            f'<div class="search-song__identity"><h3 class="search-song__title"><a class="theme-link" href="/browse/song/{row["id"]}">{esc(row["title"])}</a></h3>'
            f'<p class="search-song__uploader">{by}</p><p class="search-song__meta"> Used in {plural(row["used"], "Flipnote")} here </p></div></div>'
            f'<div class="search-song__samples">{self.samples("f.song=?", row["id"])}</div>'))

    def found_artist(self, row) -> str:
        songs = self.db.execute("SELECT id, title FROM songs WHERE artist_fold=? ORDER BY title LIMIT 5", (row["artist_fold"],)).fetchall()
        chips = "".join(f'<li><a class="search-chip" href="/browse/song/{song["id"]}">{esc(song["title"])}</a></li>' for song in songs)
        link = "/search/?" + urllib.parse.urlencode({"q": row["artist"], "mode": "song", "by": "artist"})
        return self.article("song-artist", "song-artist", (
            f'<div class="search-song-artist__header"><div class="search-result__song-icon search-song-artist__icon-wrap" aria-hidden="true"><i aria-hidden="true" class="fas fa-microphone-alt"></i></div>'
            f'<div class="search-song-artist__identity"><h3 class="search-song-artist__name"><a class="theme-link" href="{esc(link)}">{esc(row["artist"])}</a></h3>'
            f'<p class="search-song-artist__meta"> {plural(row["tracks"], "track")} </p><ul class="search-song-artist__chips">{chips}</ul></div></div>'))

    def found_comment(self, row) -> str:
        when = (row["at"] or "").replace("T", " ")[:16]
        return self.article("movie", "movie", (
            f'<div class="search-movie__header"><a class="search-movie__thumb-link" href="/watch/{row["flipnote"]}"><img class="search-movie__thumb" '
            f'src="{self.thumb(row["owner"], row["flipnote"])}" alt="" loading="lazy"></a><div class="search-movie__identity"><p class="search-movie__uploader">'
            f'{self.person(row["fsid"], row["name"])} on <a class="theme-link" href="/watch/{row["flipnote"]}">{esc(row["on_title"] or row["flipnote"])}</a></p>'
            f'<p class="search-movie__meta"> {esc(when)} · {count(row["stars"])} ★</p>{self.comment_body(row)}</div></div>'))

    def search(self) -> tuple[int, str]:
        query = " ".join(self.args.get("q", "").split())[:200]
        mode = self.args.get("mode") if self.args.get("mode") in self.MODES else ""
        bar = (f'<form role="search" method="get" action="/search/" autocomplete="off" class="search-bar search-bar--compact"><div class="search-bar__field">'
               f'<i aria-hidden="true" class="fas fa-search search-bar__icon"></i><input type="text" name="q" id="query" class="search-bar__input" autocomplete="off" '
               f'aria-label="Search" placeholder="Username, FSID, Flipnote, song, artist, channel or comment" value="{esc(query)}"{"" if query else " autofocus"}>'
               f'<button type="submit" class="search-bar__submit ugobtn">Search</button></div>'
               f'<p class="search-bar__tip">Searches this library. You can enter things like &#x27;Austin&#x27; and find results like &#x27;ÄuらtÎn&#x27;.</p></form>')
        rail, main = "", ""
        if query:
            size = 10
            page = max(1, number(self.args.get("page")) or 1)
            found = {key: self.find(key, query, 5 if not mode else size, (page - 1) * size if key == mode else 0) for key in self.MODES}
            totals = {key: total for key, (total, _items) in found.items()}
            entries = [("", "All", sum(totals.values()))] + [(key, label, totals[key]) for key, label in self.MODES.items()]
            for key, label, total in entries:
                address = "/search/?" + urllib.parse.urlencode({"q": query, **({"mode": key} if key else {})})
                chosen = ' search-rail__item--active" aria-current="page' if key == mode else ""
                rail += (f'<a class="search-rail__item{chosen}" href="{esc(address)}"><span class="search-rail__label">{label}</span>'
                         f'<span class="search-rail__count">{count(total)}</span></a>')
            for key in ([mode] if mode else self.MODES):
                total, items = found[key]
                if not total and not mode:
                    continue
                address = "/search/?" + urllib.parse.urlencode({"q": query, "mode": key})
                more = (f'<a href="{esc(address)}" class="search-section__more"> See more <i aria-hidden="true" class="fa fa-arrow-right"></i></a>'
                        if not mode and total > len(items) else "")
                tools = (self.filters("/search/", self.args.get("sort", ""), hide=("find",), keep={"q": query, "mode": mode}, first="Best match")
                         if mode == "movie" else "")
                main += (f'<section class="search-section search-section--{key}"><header class="search-section__header"><h2 class="search-section__title"> {self.MODES[key]} '
                         f'<span class="search-section__count">{count(total)}</span></h2>{more}</header>{tools}<div class="search-section__items">{"".join(items)}</div></section>')
            if mode:
                main += self.search_pager(page, max(1, -(-totals[mode] // size)))
            if not any(totals.values()):
                main = f'<p class="os-empty">Nothing in this library matches “{esc(query)}”.</p>'
            outside = f"{ORIGIN}/search/?{urllib.parse.urlencode({'q': query})}"
            main += (f'<p class="os-empty">{self.anchor(outside, "Search sudomemo.net for “" + esc(query) + "”", "ugobtn")}</p>')
        body = (f'<div class="row page-inner"><div class="col-12 px-0 px-sm-2"><div class="card panel-body-only search-pane"><div class="card-body theme-panel-body search-pane__body p-0">'
                f'<div class="search-pane__search">{bar}</div>')
        if query:
            body += (f'<div class="row no-gutters split-pane"><div class="col-12 col-lg-3 split-pane__aside"><div class="search-rail-sticky-wrapper"><nav class="search-rail" aria-label="Kinds of results">{rail}</nav></div></div>'
                     f'<div class="col-12 col-lg-9 split-pane__main">{main}</div></div>')
        return 200, self.layout("search", f"{query} - Search" if query else "Search", body + "</div></div></div></div>")

    def search_pager(self, page: int, pages: int) -> str:
        if pages <= 1:
            return ""

        def button(name: str, look: str, target: int) -> str:
            if target == page or not 1 <= target <= pages:
                return f'<span class="pagination__button pagination__button--{name} pagination__button--disabled"><i aria-hidden="true" class="fa {look}"></i></span>'
            return f'<a class="pagination__button pagination__button--{name}" href="{esc(self.url(page=target))}" aria-label="{name} page"><i aria-hidden="true" class="fa {look}"></i></a>'
        return (f'<div class="col-sm-12 col-lg-8 my-3 mx-auto os-spread">{button("first", "fa-angle-double-left", 1)}{button("prev", "fa-angle-left", page - 1)}'
                f'<div class="pagination__counter">{page} / {pages}</div>{button("next", "fa-angle-right", page + 1)}{button("last", "fa-angle-double-right", pages)}</div>')

    # looking after the library -------------------------------------------------

    def token(self, following: str = "/library") -> str:
        return f'<input type="hidden" name="token" value="{self.app.token}"><input type="hidden" name="next" value="{esc(following)}">'

    def finished(self) -> str:
        """Changes whenever a job ends: how a page notices that it is out of date."""
        return ":".join(str(value) for value in (*self.db.execute("SELECT COUNT(*), MAX(id), MAX(updated_at) FROM queue WHERE state NOT IN ('running', 'waiting') AND NOT (state='paused' AND COALESCE(parked, 0)=1)").fetchone(),
                                                 self.db.execute("SELECT SUM(turn) FROM queue WHERE turn<?", (LAST,)).fetchone()[0]))

    def named(self, table: str, key: str) -> str:
        """The name of something in the library, or its number."""
        column = {"people": "fsid"}.get(table, "id")
        row = self.db.execute(f"SELECT {'title' if table in ('flipnotes', 'news') else 'name'} FROM {table} WHERE {column}=?", (key,)).fetchone()
        return str(row[0]) if row and row[0] else key

    def job_name(self, job) -> str:
        """What a job is about, in a few words."""
        kind, target = job["kind"], job["target"] or ""
        if kind in ("s2r", "merge", "export"):
            return {"s2r": "Original Flipnotes from ", "merge": "Merge ", "export": "Pack "}[kind] + Path(target).name
        if kind == "comments":
            return "The rest of long comment lists"
        if kind == "lists":
            return "Playlists and shelves" + (f" of {self.named('people', target)}" if target else "")
        if kind == "creator":
            return self.named("people", target)
        if kind == "news":
            what = f"“{self.named('news', target)}”" if target else "Sudomemo News"
            return f"The Flipnotes shown in {what}" if job["mode"] == "notes" else what
        if kind == "section":
            return f"All channels of {self.app.categories().get(int(target), target)}"
        if kind == "family":
            inner, _, about = target.partition(":")
            return f"Genealogy of {self.job_name({'kind': inner, 'target': about, 'mode': ''})}"
        return f"{kind.capitalize()} {self.named(kind + 's', target)}"

    def queue(self) -> str:
        """What is being archived, what is waiting, and how the last jobs went."""
        worker = self.app.worker
        running, rest = {live["id"]: live for live in worker.running()}, worker.resting()
        lines, unfinished = "", 0

        def small(action: str, job, text: str, look: str) -> str:
            return (f'<form method="post" action="/archive/{action}" class="d-inline">{self.token()}<input type="hidden" name="job" value="{job["id"]}">'
                    f'<button class="os-add" title="{esc(text)}" aria-label="{esc(text)}">{icon(look)}</button></form>')
        ended = self.db.execute("SELECT * FROM queue WHERE state IN ('done', 'failed') ORDER BY id DESC LIMIT 20").fetchall()  # first, or one that ends just now is there twice
        jobs = self.db.execute("SELECT * FROM queue WHERE state='asking' ORDER BY id DESC").fetchall()
        in_line = self.db.execute("SELECT * FROM queue WHERE state IN ('running', 'waiting', 'paused') ORDER BY state='running' DESC, place, turn, id").fetchall()
        ends = {}  # the first and the last one of what reads from Sudomemo, and of what stays on this computer
        for job in in_line:
            ends.setdefault(job["kind"] in NETWORK, [job["id"], 0])[1] = job["id"]
        shown = in_line[:200]

        def tools(job, what: str, going: bool) -> str:
            """The buttons of one line; they all belong to the one form below the list."""
            first, last = ends[job["kind"] in NETWORK]
            wanted = [("first", f"Put {what} first", "fa-angle-double-up", job["id"] != first), ("up", f"Move {what} up", "fa-arrow-up", job["id"] != first),
                      ("down", f"Move {what} down", "fa-arrow-down", job["id"] != last),
                      ("pause", f"Pause {what}", "fa-pause", going), ("resume", f"Resume {what}", "fa-play", not going),
                      ("remove", f"Take {what} off the list", "fa-times", job["state"] != "running")]
            return '<span class="os-tools">' + "".join(
                f'<button form="os-line" name="do" value="{do}:{job["id"]}" class="os-add" title="{esc(text)}" aria-label="{esc(text)}">{icon("fas fa-fw " + look)}</button>'
                if show else '<span class="os-gone"></span>' for do, text, look, show in wanted if show or do in ("first", "up", "down")) + "</span>"
        for job in (*jobs, *shown, *ended):
            what, live, network = self.job_name(job), running.get(job["id"]), job["kind"] in NETWORK
            begin = f'<li class="os-line" draggable="true" data-job="{job["id"]}" data-lane="{int(network)}">'
            remove = small("dismiss", job, f"Take {what} off the list", "fas fa-fw fa-times")
            if live and job["state"] == "running":
                total, done, left = live["total"], live["done"], worker.time_left(live)
                about = (f"{count(done)} of {count(total)}" if total else "") + (f" · {left}" if left and not rest else "")
                share = min(100, round(100 * done / total)) if total else 0
                note = (f'<span class="os-rest">{icon("fas fa-fw fa-coffee")} {rest[1]}. This goes on by itself {esc(clock(rest[0]))}.</span>'
                        if rest and network else esc(live["message"]))
                lines += (f'{begin}<div class="os-running"><b>{esc(what)}</b> <span class="float-right">{about}</span>'
                          f'<div class="os-bar"><span style="width:{share}%"></span></div><small>{note}</small></div>{tools(job, what, True)}</li>')
            elif job["state"] == "asking":
                lines += f'<li class="os-ask">{self.question(job)}</li>'
            elif job["state"] in ("waiting", "running"):
                lines += (f'{begin}<div>{icon("fas fa-fw fa-hourglass-half")} {esc(what)} <small>{esc(job["message"] or "waiting")}</small></div>{tools(job, what, True)}</li>')
            elif job["state"] == "paused":
                unfinished += not job["parked"]
                lines += f'{begin}<div>{icon("fas fa-fw fa-pause")} <b>{esc(what)}</b> <small>{esc(job["message"])}</small></div>{tools(job, what, False)}</li>'
            else:
                more = ""
                if job["kind"] == "export" and job["state"] == "done":
                    more = (f'<form method="post" action="/library/show" class="d-inline">{self.token()}<input type="hidden" name="job" value="{job["id"]}">'
                            '<button class="ugobtn">Show it in its folder</button></form> ')
                elif job["state"] == "failed" and network and job["kind"] != "comments":
                    more = self.start_button(job["kind"], job["target"] or "", "Try again", "fas fa-fw fa-redo", job["mode"] or "", wants=job["wants"] or "") + " "
                elif job["kind"] == "channel" and self.db.execute("SELECT 1 FROM channels WHERE id=? AND read_page>0", (job["target"],)).fetchone():
                    more = self.start_button("channel", job["target"], f"The next {PART}", mode="part") + " "
                look = "fa-check" if job["state"] == "done" else "fa-exclamation-triangle"
                lines += f'<li>{icon(f"fas fa-fw {look}")} {esc(job["message"])} {more}<small class="os-quiet">{esc(shown_time(job["updated_at"]))}</small>{remove}</li>'
        if not lines:
            return ""
        def whole(action: str, text: str, look: str, extra: str = "") -> str:
            return (f'<form method="post" action="/archive/{action}" class="d-inline">{self.token()}<button class="ugobtn{extra}">{icon("fas fa-fw " + look)} {text}</button></form> ')
        top = whole("resume", "Continue", "fa-play") if unfinished else ""
        top += whole("stop", "Pause everything", "fa-pause") if any(job["state"] in ("running", "waiting") for job in in_line) else ""
        if jobs or in_line:
            top += whole("cancel", "Cancel everything", "fa-ban", " os-cancel")
            hint = ("The first one is done first. Drag a line to another place, or use its arrows. " if len(in_line) > 1 else "") + "Cancelling stops at once and empties this list; what is saved stays."
            top = f'<div class="mb-1">{top}</div><p class="os-quiet mb-2">{hint}</p>'
        if len(in_line) > len(shown):
            lines += f'<li class="os-quiet">{count(len(in_line) - len(shown))} more are waiting behind these.</li>'
        line = f'<form id="os-line" method="post" action="/archive/line">{self.token()}</form>'
        return card("Progress", f'{top}<ul class="os-queue">{lines}</ul>{line}', "fas fa-fw fa-sync-alt", extra="mb-3")

    def question(self, job) -> str:
        """A channel or a category turned out to be big: how much of it is wanted?"""
        if job["kind"] == "section":
            return self.section_question(job)
        if job["kind"] == "comments":
            return self.comments_question(job)
        if job["kind"] == "family":
            return self.family_question(job)
        channel = job["target"]
        row = self.db.execute("SELECT name, flipnotes FROM channels WHERE id=?", (channel,)).fetchone()
        saved = self.db.execute("SELECT COUNT(*) FROM flipnotes WHERE channel=?", (channel,)).fetchone()[0]
        size = (row["flipnotes"] if row else 0) or 0
        reach = max(PART, min(size, 2 * LISTED) - saved)
        text = f'{icon("fas fa-fw fa-question-circle")} <b>{esc(row["name"] if row else channel)}</b> has {plural(size, "Flipnote")}'
        text += f", and {count(saved)} of them are here already. " if saved else ". "
        text += f"That is a lot, so it is saved in parts of {PART}. Other things you add are done in between, and you can stop at any time."
        if size > LISTED:
            text += f" Sudomemo's lists end after {count(LISTED)} Flipnotes, so only the {count(LISTED)} newest and the {count(LISTED)} most popular ones can be saved."
        if reach * 350_000 > shutil.disk_usage(self.library.folder).free - 1e9:
            text += " <b>There is not enough free space on this disk for all of them.</b>"
        return (f'<p class="mb-2">{text}</p>{self.start_button("channel", channel, f"Only {PART} ({effort(PART)})", "fas fa-fw fa-plus", "part")} '
                f'{self.start_button("channel", channel, f"All of them, in parts ({effort(reach)})", "fas fa-fw fa-layer-group", "all")} '
                f'<form method="post" action="/archive/dismiss" class="d-inline">{self.token()}<input type="hidden" name="job" value="{job["id"]}"><button class="ugobtn">Not now</button></form>')

    def family_question(self, job) -> str:
        """Genealogies can be far bigger than what someone wanted to save."""
        left, name = number(loads(job["data"], {}).get("left")) or 0, self.job_name(job)
        text = (f'{icon("fas fa-fw fa-question-circle")} <b>{esc(name)}</b>: {plural(left, "Flipnote")} that {"is" if left == 1 else "are"} not here yet. '
                f"That is a lot, so it is saved in parts of {PART}, and other things go on in between. More can turn up on the way.")
        if left * 550_000 > shutil.disk_usage(self.library.folder).free - 1e9:
            text += " <b>There is not enough free space on this disk for all of them.</b>"
        some = min(PART, left)
        return (f'<p class="mb-2">{text}</p>{self.start_button("family", job["target"], f"Only {some} ({effort(some)})", "fas fa-fw fa-plus", "part")} '
                f'{self.start_button("family", job["target"], f"All of them ({effort(left)})", "fas fa-fw fa-sitemap", "all")} '
                f'<form method="post" action="/archive/dismiss" class="d-inline">{self.token()}<input type="hidden" name="job" value="{job["id"]}"><button class="ugobtn">Not now</button></form>')

    def comments_question(self, job) -> str:
        """Which of the big comment lists are read to the end?"""
        rows = []
        for flipnote in loads(job["data"], []):
            row = self.db.execute("SELECT id, title, comments, (SELECT COUNT(*) FROM comments c WHERE c.flipnote=f.id) AS saved FROM flipnotes f WHERE id=?", (flipnote,)).fetchone()
            rows += [row] if row else []
        rows.sort(key=lambda row: row["saved"] - (row["comments"] or 0))
        shown, lines, left, asked = rows[:100], "", 0, parse_time(job["updated_at"])
        until = asked.timestamp() + ANSWER_TIME if asked else 0
        early = f", but not before {clock(until).removeprefix('at ')}" if until > time.time() else ""
        for row in shown:
            more = max(0, (row["comments"] or 0) - row["saved"])
            left += more
            lines += (f'<li><input type="hidden" name="shown" value="{row["id"]}"><label><input type="checkbox" name="flipnote" value="{row["id"]}" checked> '
                      f'<b>{esc(row["title"] or row["id"])}</b></label> <small>{count(row["saved"])} of {count(row["comments"])} comments saved, the others take {reading_time(more)}</small> '
                      f'<a class="theme-link" href="/watch/{row["id"]}"><small>Open</small></a></li>')
        text = (f'{icon("fas fa-fw fa-question-circle")} <b>{plural(len(rows), "Flipnote")}</b> {"has" if len(rows) == 1 else "have"} a very long comment list. The newest comments are saved. '
                f'Do you want the others too? ' + (f"All of them together take {reading_time(left)}. " if len(shown) > 1 else "")
                + f"Everything else goes on meanwhile. <b>If you do nothing, they are read once everything else is done{early}.</b> "
                "If you say no, you can still resume them on the page of the Flipnote.")
        if len(rows) > len(shown):
            text += f" These are the {len(shown)} longest; the others are asked about afterwards."
        yes = "Read the ticked ones" if len(shown) > 1 else "Yes, read them"
        return (f'<form method="post" action="/archive/big-comments">{self.token()}<p class="mb-2">{text}</p><ul class="os-choose">{lines}</ul>'
                f'<button class="ugobtn" name="wanted" value="yes">{icon("fas fa-fw fa-comments")} {yes}</button> '
                f'<button class="ugobtn" name="wanted" value="no">{"No, none of them" if len(shown) > 1 else "No"}</button></form>')

    def section_question(self, job) -> str:
        """Everything in a category? How many Flipnotes that is can only be guessed before each channel was opened."""
        name, channels = self.app.categories().get(int(job["target"]), job["target"]), loads(job["data"], {}).get("channels") or []
        known = {row["id"]: (row["flipnotes"], row["saved"]) for row in self.db.execute(
            "SELECT id, flipnotes, (SELECT COUNT(*) FROM flipnotes f WHERE f.channel=channels.id) AS saved FROM channels WHERE category=?", (int(job["target"]),))}
        sizes = [known[channel][0] for channel in channels if channel in known and known[channel][0]]
        saved = sum(known[channel][1] for channel in channels if channel in known)
        text = f'{icon("fas fa-fw fa-question-circle")} <b>{esc(name)}</b> has {plural(len(channels), "channel")}'
        amount = ""
        usual = sum(sizes) / len(sizes) if len(sizes) >= min(8, len(channels)) else 38 if int(job["target"]) == WEEKLY else 0
        if usual:  # enough of them were opened before to tell; a Weekly Topic has about 38
            guess = round(usual * len(channels))
            guess = max(0, (round(guess, -2) if guess > 1000 else guess) - saved)
            text += f", with roughly {plural(guess, 'Flipnote')} that are not here yet. "
            amount = f" ({effort(guess)})"
            if guess * 550_000 > shutil.disk_usage(self.library.folder).free - 1e9:
                text += "<b>There is not enough free space on this disk for all of them.</b> "
        else:
            text += ". How many Flipnotes that is shows once they are opened; saving them can take hours or days. "
        text += "They are saved channel by channel, the newest first. Other things you add are done in between, and you can stop and continue at any time."
        return (f'<p class="mb-2">{text}</p>{self.start_button("section", job["target"], f"Save all of it{amount}", "fas fa-fw fa-layer-group", "all")} '
                f'<form method="post" action="/archive/dismiss" class="d-inline">{self.token()}<input type="hidden" name="job" value="{job["id"]}"><button class="ugobtn">Not now</button></form>')

    def library_page(self) -> tuple[int, str]:
        finished = self.finished()  # asked first, so that nothing that ends meanwhile is missed
        rows = self.db.execute(f"{self._CREATOR_SQL} ORDER BY fold").fetchall()
        totals = self.app.totals(self.db)
        add = (f'<form method="post" action="/archive/add">{self.token()}<p>Paste the address of someone\'s profile page (their Creator\'s Room) on sudomemo.net, or of a channel, a category of channels, a playlist, a single Flipnote or a news article. Several at once are fine.</p>'
               f'<div class="os-choices"><b>Save with it:</b>{self.choices(("comments", "lists", "tree"))}<small class="os-quiet">This counts for everything you add, also with the + next to a name. A genealogy with more than {PART} Flipnotes is asked about first.</small></div>'
               '<textarea name="fsid" rows="2" class="os-input" required aria-label="Addresses on sudomemo.net, or FSIDs" placeholder="https://www.sudomemo.net/user/0123456789ABCDEF@DSi"></textarea>'
               f'<button class="ugobtn mt-2">{icon("fas fa-fw fa-plus")} Archive</button></form>'
               '<p class="os-quiet mt-2 mb-0">You can also press the + next to anyone\'s name while browsing. What is in a creator\'s playlists and on their shelves is saved with them, '
               'also when other people made it. Sudomemo lets everyone open about 20 Flipnotes a minute, so a creator with 100 Flipnotes takes around 6 minutes; you can keep browsing meanwhile. '
               'When Sudomemo asks for a break, this waits and then goes on by itself. '
               'To archive an account\'s followers (or the people it follows), open its followers or following page on Sudomemo while you are signed in, '
               'save that page with your browser, and drop the saved file on this window.</p>')
        weekly = self.app.categories().get(WEEKLY, "Weekly Topics")
        bulk = ('<p class="mb-2">Sudomemo\'s news since 2014, and whole categories of channels, in one go. For a category you hear how much it is before it starts.</p>'
                f'{self.start_button("news", "", "Update the news" if self.library.meta("news_listed") else "Archive all news", "fas fa-fw fa-newspaper")} '
                f'{self.picker("section", str(WEEKLY), f"Archive all {weekly}", "fas fa-fw fa-layer-group")} '
                f'<a class="ugobtn" href="/categories/">{icon("sf sf--channels sf-header")} Other categories</a>')
        left = len(self.library.unsaved())
        lists = card("Playlists and shelves", (f'<p class="mb-2">{plural(left, "Flipnote")} in the playlists and on the shelves of your creators {"is" if left == 1 else "are"} not saved yet ({effort(left)}).</p>'
                                               + self.picker("lists", "", "Save them", "fas fa-fw fa-plus")), "fas fa-fw fa-list-ul", extra="mb-3") if left else ""
        lines = ""
        for row in rows:
            fsid, name = row["fsid"], row["name"] or row["fsid"]
            state = esc(shown_time(row["archived_at"])) if row["archived_at"] else "only original files"
            if row["archived_at"] and not row["complete"]:
                state += " (unfinished)"
            lines += (f'<tr><td><a class="theme-link" href="/user/{fsid}@DSi"><img src="{self.avatar(fsid, row["avatar"])}" alt="" class="os-face"> {esc(name)}</a></td>'
                      f'<td>{self.rank_chip(row["rank"])}</td><td>{count(row["saved"])}</td><td>{count(row["originals"])}</td><td>{state}</td><td class="os-actions">'
                      f'{self.picker("creator", fsid, "Update")} '
                      f'<a class="ugobtn" href="/library/remove/{fsid}">{icon("fas fa-fw fa-trash")} Remove</a></td></tr>')
        table = ('<div class="os-scroll os-hangs"><table class="os-table"><thead><tr><th>Creator</th><th>Rank</th><th>Flipnotes</th><th>With .ppm</th><th>Archived</th><th></th></tr></thead>'
                 f'<tbody>{lines}</tbody></table></div><div class="mt-2">{self.picker("creator", "", "Update everyone", action="update-all")}</div>'
                 '<p class="os-quiet mt-2 mb-0">With Update you choose what is read: new Flipnotes, playlists, genealogies and so on. The profile is always read. Reading all Flipnotes again takes longest, but then you can compare their numbers.</p>'
                 )
        lines = ""
        for row in self.db.execute("SELECT ch.*, (SELECT COUNT(*) FROM flipnotes f WHERE f.channel=ch.id) AS saved FROM channels ch WHERE ch.read_page IS NOT NULL ORDER BY ch.name COLLATE NOCASE").fetchall():
            channel, more = row["id"], row["read_page"]
            state = "More to get" if more else esc(shown_time(row["read_at"])) if row["read_at"] else "Some could not be read"
            buttons = (f'{self.start_button("channel", channel, f"The next {PART}", mode="part")} {self.start_button("channel", channel, "Everything, in parts", "fas fa-fw fa-layer-group", "all")}'
                       if more else self.picker("channel", channel, "Look for new ones", mode="all"))
            lines += (f'<tr><td><a class="theme-link" href="/channel/{channel}"><img src="{self.channel_icon(channel)}" alt="" class="os-face"> {esc(row["name"])}</a></td><td>{count(row["saved"])}</td>'
                      f'<td>{count(row["flipnotes"])}</td><td>{state}</td><td class="os-actions">{buttons} <a class="ugobtn" href="/library/remove/channel/{channel}">{icon("fas fa-fw fa-trash")} Remove</a></td></tr>')
        amount = lines.count("<tr>")
        table_of = ('<div class="os-scroll os-hangs"><table class="os-table"><thead><tr><th>Channel</th><th>Here</th><th>On Sudomemo</th><th>Archived</th><th></th></tr></thead>'
                    f'<tbody>{lines}</tbody></table></div>')
        if amount > 15:  # after a whole category there can be hundreds
            table_of = f'<details class="os-history"><summary>Show all {amount:,} channels</summary>{table_of}</details>'
        channels = card(f"Channels you archive ({amount:,})", table_of, "sf sf--channels sf-header", extra="mb-3") if lines else ""
        steps = "".join(f"<li>{step}</li>" for step in PPM_STEPS)
        ppm = ('<p>The original <b>.ppm</b> files play in flipnote.js exactly as on a DSi. Only their creator can export them, with RexiMemo\'s add-on:</p>'
               f'<ol>{steps}</ol>{self.chooser("s2r", "/library#ppm", "Choose the .S2R file…")}')
        merge = ('<p>Did someone send you their Offline Sudomemo library? Merging adds everything in it to yours: creators, Flipnotes, comments and pictures. '
                 'When both have the same page, the newer copy is shown and the older numbers stay for comparing.</p>'
                 '<p>Choose the .zip they sent you, or drop it anywhere on this page. If you already unpacked it, choose the folder instead.</p>'
                 f'{self.chooser("zip", "/library", "Choose the .zip…")}{self.chooser("folder", "/library", "Choose the folder…")}'
                 f'<form method="post" action="/library/open" class="mt-2 os-gap d-flex">{self.token()}<input name="path" class="os-input" required aria-label="Path of a library folder, .zip or .S2R file" placeholder="…or paste where it is on this computer">'
                 '<button class="ugobtn">Merge</button></form>'
                 '<p class="os-quiet mt-2 mb-0">Only its contents are read. The other library stays as it is, and the program inside it is never started.</p>')

        def packer(kind: str, text: str) -> str:
            return (f'<form method="post" action="/library/export" class="d-inline">{self.token()}<input type="hidden" name="kind" value="{kind}">'
                    f'<button class="ugobtn">{icon("fas fa-fw fa-file-archive")} {text}</button></form>')
        share = ('<p class="mb-1">Send your library to someone as one file. They can open it as it is, or merge it into their own.</p>'
                 f'<p>{packer("all", "Make a .zip of everything")}</p>'
                 '<p>To send only a part, press <b>Export</b> on the page of a creator, a Flipnote or a group, or after <b>Choose several</b> above a list. That .zip opens by itself too.</p>'
                 '<p class="mb-1">Or give away just the program, for someone who wants to start their own library. Nothing of yours is in it.</p>'
                 f'<p>{packer("empty", "Make an empty copy")}</p>'
                 f'<p class="mb-0">This library is the folder <b>{esc(self.library.folder)}</b>. '
                 f'<form method="post" action="/library/show" class="d-inline">{self.token()}<button class="ugobtn">{icon("fas fa-fw fa-folder-open")} Open the folder</button></form></p>')
        about = ('<p class="mb-1">Only pages any visitor can see are read, slowly, following Sudomemo\'s robots.txt; nothing is ever sent except those requests, and you are never asked to sign in. '
                 'If Sudomemo asks for a break, the program waits as long as it asks for, and reads more slowly afterwards.</p>'
                 '<p class="mb-0">Sudomemo\'s pages carry a notice saying automated tools are not authorized to access its content. Whether to archive is your decision. '
                 'Flipnotes and comments belong to their creators: please remove anyone who asks not to be in a library you share.</p>')
        welcome = card("Welcome to Offline Sudomemo", (
            '<p>This library is still empty. There are three ways to fill it:</p><ul class="os-ways">'
            '<li><a class="theme-link" href="#merge">Merge a library someone sent you</a>, and everything in it becomes part of yours.</li>'
            '<li><a class="theme-link" href="#add">Save creators or channels from Sudomemo</a>. You only need the address of the page.</li>'
            '<li><a class="theme-link" href="#ppm">Add your own original Flipnotes</a>, exported with RexiMemo\'s Firefox add-on.</li></ul>'),
            "fas fa-fw fa-star", extra="mb-3") if not totals["flipnotes"] and not rows else ""
        body = (f'<div class="row pt-sm-1" data-library="{esc(finished)}"><div class="col-md-12 px-0"><div id="os-queue">{self.queue()}</div>{welcome}<div id="os-found">{self.found()}</div>'
                f'{lists}<div id="add">{card("Save from Sudomemo", add, "fas fa-fw fa-plus", extra="mb-3")}</div>{card("Save a lot at once", bulk, "fas fa-fw fa-layer-group", extra="mb-3")}<div id="merge">{card("Merge another library", merge, "fas fa-fw fa-code-merge", extra="mb-3")}</div>'
                f'{card(f"Creators in this library ({len(rows):,})", table, "fas fa-fw fa-users", extra="mb-3") if rows else ""}{channels}'
                f'<div id="ppm">{card("Original Flipnotes (.ppm)", ppm, "sf sf--fw sf--flipnote-frog", extra="mb-3")}</div>'
                f'{card("Share this library", share, "fas fa-fw fa-share-alt", extra="mb-3") if totals["flipnotes"] or rows else ""}{card("Good to know", about, "fas fa-fw fa-info-circle", extra="mb-3")}</div></div>')
        return 200, self.layout("browse", "My library", body)

    def found(self) -> str:
        """What this computer has lying around that could be added, with one button each."""
        lines = ""
        for item in self.app.found():
            path = item["path"]
            if "owner" in item:
                what = f'{plural(item["count"], "original Flipnote")} of {esc(item["owner"])}'
            else:
                what = f'A library with {plural(item["creators"], "creator")} and {plural(item["flipnotes"], "Flipnote")}. '
                what += f'{plural(item["others"], "Flipnote")} from playlists, shelves and channels that you do not have. ' if item["others"] else ""
                what += " ".join(f"{text}: {esc(', '.join(names[:4]))}{f' and {len(names) - 4:,} more' if len(names) > 4 else ''}."
                                 for text, names in (("New for you", item["new"]), ("Newer or more complete", item["newer"])) if names)
            lines += (f'<li>{icon("fas fa-fw fa-file-archive")} <b>{esc(path.name)}</b> <small class="os-quiet">in {esc(path.parent.name or path.parent)}</small>'
                      f'<form method="post" action="/library/open" class="float-right">{self.token("/library")}<input type="hidden" name="path" value="{esc(path)}">'
                      f'<button class="ugobtn">{"Add" if "owner" in item else "Merge"}</button></form><br>{what}</li>')
        return card("Found on this computer", f'<ul class="os-queue mb-0">{lines}</ul>', "fas fa-fw fa-search", extra="mb-3") if lines else ""

    # groups: someone's own collections of creators and Flipnotes ---------------

    _IN_GROUP = ("(f.fsid IN (SELECT target FROM collected WHERE collection=? AND kind='creator') "
                 "OR f.id IN (SELECT target FROM collected WHERE collection=? AND kind='flipnote'))")

    def groups(self) -> list:
        return self.db.execute("SELECT id, name, note, made_at, changed_at FROM collections WHERE gone=0 ORDER BY fold, id").fetchall()

    @staticmethod
    def several(kind: str) -> str:
        """The button to choose some of the Flipnotes or creators in a list; the page's script shows it when there are any."""
        return f'<button type="button" class="ugobtn" data-several="{kind}" hidden>{icon("fas fa-fw fa-check-square")} Choose several</button>'

    def chosen_bar(self) -> str:
        """What can be done with the chosen ones, at the bottom of the window."""
        groups, here = self.groups(), id_in(r"^/groups/([0-9a-f]{16})/?$", self.path)
        options = "".join(f'<option value="{row["id"]}">{esc(row["name"])}</option>' for row in groups if row["id"] != here)
        take = (f'<button class="ugobtn" formaction="/groups/take" name="from" value="{here}" formnovalidate data-needs>{icon("fas fa-fw fa-minus")} Take out of this group</button>' if here else "")
        return (f'<form id="os-chosen" method="post" action="/groups/add" hidden>{self.token(self.here())}<b role="status">0 chosen</b>'
                '<button type="button" class="ugobtn" data-all>All on this page</button>'
                f'<select name="group" class="os-input" aria-label="Group">{options}<option value="new">New group…</option></select>'
                f'<input name="name" class="os-input" maxlength="{GROUP_LENGTH}" placeholder="Name of the new group" aria-label="Name of the new group" required>'
                f'<button class="ugobtn" data-needs>{icon("fas fa-fw fa-plus")} Add to group</button>{take}'
                f'<button class="ugobtn" formaction="/library/export" name="kind" value="some" formnovalidate data-needs title="Make one .zip of these, with the program">{icon("fas fa-fw fa-file-archive")} Export</button>'
                '<button type="button" class="ugobtn" data-end>Cancel</button></form>')

    def group_form(self, kind: str, target: str) -> str:
        """Every group with a box to tick, for one creator or Flipnote."""
        within = {row[0] for row in self.db.execute("SELECT collection FROM collected WHERE kind=? AND target=?", (kind, target))}
        groups = self.groups()
        boxes = "".join(f'<li><label class="os-choice"><input type="checkbox" name="group" value="{row["id"]}"{" checked" if row["id"] in within else ""}> {esc(row["name"])}</label>'
                        f'<input type="hidden" name="shown" value="{row["id"]}"></li>' for row in groups)
        return (f'<form method="post" action="/groups/set">{self.token(self.here())}<input type="hidden" name="{kind}" value="{esc(target)}">'
                + (f'<ul class="os-choose">{boxes}</ul>' if boxes else "")
                + f'<input name="name" class="os-input" maxlength="{GROUP_LENGTH}" placeholder="{"…or a new group" if boxes else "Name of a new group"}" aria-label="Name of a new group">'
                f'<button class="ugobtn mt-1">{icon("fas fa-fw fa-check")} Save</button></form>')

    def group_picker(self, kind: str, target: str) -> str:
        return f'<details class="os-pick"><summary class="ugobtn">{icon("fas fa-fw fa-layer-group")} Groups</summary>{self.group_form(kind, target)}</details>'

    def groups_card(self, row) -> str:
        """Beside a Flipnote: the groups it is in, by itself or with its creator."""
        found = self.db.execute("SELECT g.id, g.name, MAX(i.kind='flipnote') AS itself FROM collections g JOIN collected i ON i.collection=g.id WHERE g.gone=0 AND "
                                "((i.kind='flipnote' AND i.target=?) OR (i.kind='creator' AND i.target=?)) GROUP BY g.id ORDER BY g.fold", (row["id"], row["fsid"])).fetchall()
        lines = "".join(f'<li><a class="theme-link" href="/groups/{group["id"]}">{esc(group["name"])}</a>{"" if group["itself"] else " <small>(with its creator)</small>"}</li>' for group in found)
        return card("Groups", (f'<ul class="os-ways mb-2">{lines}</ul>' if lines else "") + self.group_picker("flipnote", row["id"]).replace(" Groups</summary>", " Put in a group</summary>"),
                    "fas fa-fw fa-layer-group", body_class="p-2")

    def group_amount(self, group: str) -> int:
        return self.db.execute(f"SELECT COUNT(*) FROM flipnotes f WHERE {self._IN_GROUP}", (group, group)).fetchone()[0]

    def group_people(self, group: str) -> list:
        return self.db.execute("SELECT i.target AS fsid, COALESCE(c.name, p.name, i.target) AS name, COALESCE(NULLIF(c.avatar, ''), p.avatar) AS avatar, "
                               "(SELECT COUNT(*) FROM flipnotes f WHERE f.fsid=i.target) AS saved FROM collected i LEFT JOIN creators c ON c.fsid=i.target "
                               "LEFT JOIN people p ON p.fsid=i.target WHERE i.collection=? AND i.kind='creator' ORDER BY COALESCE(c.fold, p.fold, i.target), i.target", (group,)).fetchall()

    def group_list(self) -> tuple[int, str]:
        cards = ""
        for row in self.groups():
            group, people = row["id"], self.group_people(row["id"])
            flipnotes = self.group_amount(group)
            faces = "".join(f'<img src="{self.avatar(person["fsid"], person["avatar"])}" alt="{esc(person["name"])}" title="{esc(person["name"])}" class="os-face">' for person in people[:8])
            faces += f' <small>and {len(people) - 8:,} more</small>' if len(people) > 8 else ""
            thumbs = "".join(f'<div class="thumb"><a href="/watch/{note["id"]}"><img src="{self.thumb(note["fsid"], note["id"])}" alt="{esc(note["title"])}" title="{esc(note["title"])}" loading="lazy"{self.preview(note)}></a></div>'
                             for note in self.db.execute(f"SELECT f.id, f.fsid, f.title, f.mp4 FROM flipnotes f WHERE {self._IN_GROUP} ORDER BY f.hot DESC, f.id LIMIT 6", (group, group)))
            cards += (f'<div class="channel-card"><div class="header"><h3 class="title">{icon("fas fa-fw fa-layer-group")} <a href="/groups/{group}">{esc(row["name"])}</a></h3></div>'
                      f'<div class="description">{esc(row["note"])}<p class="os-quiet my-1">{plural(len(people), "creator")}, {plural(flipnotes, "Flipnote")}</p>'
                      f'<div class="os-faces">{faces}</div></div><div class="category-page-thumbs">{thumbs}</div></div>')
        make = (f'<form method="post" action="/groups/new" class="os-filters">{self.token("/groups")}<input name="name" class="os-input os-find" maxlength="{GROUP_LENGTH}" required '
                f'placeholder="For example: Friends" aria-label="Name of the new group"><button class="ugobtn">{icon("fas fa-fw fa-plus")} Make a group</button></form>')
        text = ('<p class="mb-1">Groups are your own collections of creators and single Flipnotes. A group shows all their Flipnotes on one page.</p>' + make
                + '<p class="os-quiet mb-0">To fill a group, press Choose several above any list, or Groups on the page of a creator or a Flipnote. One can be in several groups.</p>')
        head = card("Groups", text, "fas fa-fw fa-layer-group", extra="mb-3", body_class="p-2")
        return 200, self.layout("categories", "Groups", f'<div class="row pt-sm-1 page-inner"><div class="col-md-12 px-0">{head}<div class="channels-grid">{cards}</div></div></div>')

    def group(self, group: str) -> tuple[int, str]:
        row = self.db.execute("SELECT * FROM collections WHERE id=? AND gone=0", (group,)).fetchone()
        if not row:
            return self.no_group()
        sort, both = self.sort("recent"), (group, group)
        where, inputs = self.wanted((self._IN_GROUP,), both)
        total, grid, pager = self.flipnotes(sort, where, inputs)
        people, everything = self.group_people(group), self.group_amount(group)
        tabs = "".join(f'<a class="ugobtn{" ugobtn-current" if key == sort else ""}" href="{esc(self.url(sort=key))}">{text}</a>'
                       for key, text in (("recent", "Latest"), ("popular", "Popular"), ("hot", "Hot")))
        note = f'<p class="mb-2 os-note">{esc(row["note"])}</p>' if row["note"] else ""
        shown = f"{total:,} of {plural(everything, 'Flipnote')}" if total != everything else plural(everything, "Flipnote")
        head = (f'{note}<div class="d-flex flex-wrap align-items-center justify-content-between"><div class="ugobtn-group">{tabs}</div>{pager}</div>'
                + self.filters(f"/groups/{group}", sort, (self._IN_GROUP,), both))
        if not everything:
            grid = self.grid([], "There are no Flipnotes in this group yet. Add creators beside this, or press Choose several above any list of Flipnotes.")
        lines = "".join(
            f'<li><img src="{self.avatar(person["fsid"], person["avatar"])}" alt="" class="os-face"><div>{self.person(person["fsid"], person["name"])}<br>'
            f'<a class="theme-link os-quiet" href="/groups/{group}?by={person["fsid"]}">{plural(person["saved"], "Flipnote")}</a></div>'
            f'<button class="os-add" name="creator" value="{person["fsid"]}" title="Take {esc(person["name"])} out of this group" aria-label="Take {esc(person["name"])} out of this group">{icon("fas fa-fw fa-times")}</button></li>'
            for person in people)
        within = {person["fsid"] for person in people}
        others = "".join(f'<li><label class="os-choice"><input type="checkbox" name="creator" value="{other["fsid"]}"> {esc(other["name"] or other["fsid"])}</label></li>'
                         for other in self.db.execute("SELECT fsid, name FROM creators ORDER BY fold") if other["fsid"] not in within)
        add = (f'<details class="os-pick"><summary class="ugobtn">{icon("fas fa-fw fa-plus")} Add creators</summary><form method="post" action="/groups/add">{self.token(self.here())}'
               f'<input type="hidden" name="group" value="{group}"><input type="search" class="os-input mb-1" placeholder="Find a name" aria-label="Find a name" data-narrow>'
               f'<ul class="os-choose">{others}</ul><button class="ugobtn">{icon("fas fa-fw fa-plus")} Add the ticked ones</button></form></details>') if others else ""
        side = card(f"Creators <small>({len(people):,})</small>", (f'<form method="post" action="/groups/take">{self.token(self.here())}<input type="hidden" name="from" value="{group}"><ul class="os-members">{lines}</ul></form>'
                                                                   if lines else '<p class="mb-2">No whole creators yet, only single Flipnotes.</p>' if everything else "") + add, "fas fa-fw fa-crown", body_class="p-2")
        absent = [item[0] for item in self.db.execute("SELECT target FROM collected WHERE collection=? AND kind='flipnote' AND target NOT IN (SELECT id FROM flipnotes) ORDER BY added_at DESC", (group,))]
        if absent:  # from someone else's library, or not archived yet
            links = "".join(f"<li>{self.anchor(f'/watch/{flipnote}', flipnote)}</li>" for flipnote in absent[:50])
            side += card("Not saved here", f'<details><summary>{plural(len(absent), "Flipnote")} of this group {"is" if len(absent) == 1 else "are"} not in this library</summary><ul class="os-ways">{links}</ul></details>', "fas fa-fw fa-question", body_class="p-2")
        edit = (f'<details class="os-pick"><summary class="ugobtn">{icon("fas fa-fw fa-pencil")} Change</summary><form method="post" action="/groups/change">{self.token(f"/groups/{group}")}<input type="hidden" name="group" value="{group}">'
                f'<input name="name" class="os-input mb-1" maxlength="{GROUP_LENGTH}" required value="{esc(row["name"])}" aria-label="Name">'
                f'<textarea name="note" class="os-input" rows="3" maxlength="{GROUP_NOTE}" placeholder="Description, if you like" aria-label="Description">{esc(row["note"])}</textarea>'
                f'<button class="ugobtn mt-1">{icon("fas fa-fw fa-check")} Save</button></form></details> <a class="ugobtn" href="/groups/{group}/delete">{icon("fas fa-fw fa-trash")} Delete</a>')
        if everything:
            edit += f' <button class="ugobtn" form="os-pack" title="Make one .zip of this group, with the program">{icon("fas fa-fw fa-file-archive")} Export</button>{self.pack_form("pack", group)}'
        side += card("This group", f'{edit}<p class="os-quiet mt-2 mb-0">Made on {esc(shown_time(row["made_at"]))}. It goes along when you send your library to someone.</p>', "fas fa-fw fa-layer-group", body_class="p-2")
        title = f'<a class="os-on-title" href="/groups">Groups</a> {icon("fa fa-chevron-right")} {esc(row["name"])} <small>({shown})</small>'
        body = (f'<div class="row"><div class="col-md-12 px-0">{card(title, head, "fas fa-fw fa-layer-group", extra="mb-3", body_class="p-2")}</div></div>'
                f'<div class="row"><div class="col-md-12 col-lg-8 px-0 mb-3">{grid}{pager}</div><div class="col-md-12 col-lg-4 px-0 pl-lg-3">{side}</div></div>')
        return 200, self.layout("browse", row["name"], body, self.list_stamp(where, inputs))

    def no_group(self) -> tuple[int, str]:
        text = '<p>This group does not exist, or was deleted.</p><a class="ugobtn" href="/groups">All groups</a>'
        return 404, self.layout("browse", "Not found", f'<div class="row pt-sm-1"><div class="col-md-12 px-0">{card("Groups", text, "fas fa-fw fa-layer-group", extra="mb-3")}</div></div>')

    def delete_group_page(self, group: str) -> tuple[int, str]:
        row = self.db.execute("SELECT name FROM collections WHERE id=? AND gone=0", (group,)).fetchone()
        if not row:
            return self.no_group()
        text = (f'<p>Delete the group <b>{esc(row["name"])}</b>? Its creators and Flipnotes stay in your library; only the group goes.</p>'
                f'<form method="post" action="/groups/delete" class="d-inline">{self.token("/groups")}<input type="hidden" name="group" value="{group}">'
                f'<button class="ugobtn">{icon("fas fa-fw fa-trash")} Delete the group</button></form> <a class="ugobtn" href="/groups/{group}">Keep</a>')
        return 200, self.layout("browse", f"Delete {row['name']}", f'<div class="row pt-sm-1"><div class="col-md-12 px-0">{card("Delete a group", text, "fas fa-fw fa-trash", extra="mb-3")}</div></div>')

    def chooser(self, kind: str, following: str, text: str) -> str:
        """A button that opens this computer's own file window."""
        return (f'<form method="post" action="/library/pick" class="os-choose">{self.token(following)}<input type="hidden" name="kind" value="{kind}">'
                f'<button class="ugobtn">{icon("fas fa-fw fa-folder-open")} {esc(text)}</button></form> ')

    def remove_page(self, fsid: str) -> tuple[int, str]:
        row = self.db.execute(f"{self._CREATOR_SQL} WHERE fsid=?", (fsid,)).fetchone()
        saved = self.db.execute("SELECT COUNT(*) FROM flipnotes WHERE fsid=?", (fsid,)).fetchone()[0]
        if row is None and not saved:
            return self.missing("This creator is not in the library.")
        name = self.named("people", fsid)
        what = f"Their page, {plural(saved, 'Flipnote')} with videos, {plural(row['originals'], 'original .ppm file')}" if row else f"{plural(saved, 'Flipnote')} with videos"
        text = (f'<p>Remove <b>{esc(name)}</b> ({fsid}) from this library? {what} and the comments on them are deleted from this folder. '
                'Comments they left on other creators\' Flipnotes stay, and so do Flipnotes by other people that came with their playlists. This cannot be undone.</p>')
        return self.removing("creator", name, text, "fsid", fsid)

    def remove_channel_page(self, channel: str) -> tuple[int, str]:
        if not self.db.execute("SELECT 1 FROM channels WHERE id=? AND read_page IS NOT NULL", (channel,)).fetchone():
            return self.missing("This channel was not archived.")
        name, amount = self.named("channels", channel), len(self.library.only_from_channel(channel))
        verb = "is" if amount == 1 else "are"
        text = (f'<p>Remove <b>{esc(name)}</b> from the channels you archive? {plural(amount, "Flipnote")} that {verb} here only because of it {verb} deleted from this folder, with videos and comments. '
                'Flipnotes by creators in your library, and ones in playlists or on shelves, stay. This cannot be undone.</p>')
        return self.removing("channel", name, text, "channel", channel)

    def removing(self, what: str, name: str, text: str, field: str, value: str) -> tuple[int, str]:
        form = (f'<form method="post" action="/archive/remove" class="d-inline">{self.token()}<input type="hidden" name="{field}" value="{esc(value)}">'
                f'<button class="ugobtn">{icon("fas fa-fw fa-trash")} Remove</button></form> <a class="ugobtn" href="/library">Keep</a>')
        return 200, self.layout("browse", f"Remove {name}", f'<div class="row pt-sm-1"><div class="col-md-12 px-0">{card(f"Remove a {what}", text + form, "fas fa-fw fa-trash", extra="mb-3")}</div></div>')


# ------------------------------------------------------------- the local website

_APP_CSS = """/* Offline Sudomemo's own few additions; everything else is Sudomemo's saved styles. */
.os-add{border:0;background:none;color:inherit;opacity:.6;padding:0 .15em;font-size:.8em;line-height:1;cursor:pointer}
.os-add:hover,.os-add:focus-visible{opacity:1}
.flipnote-item-info .username,.flipnote-item-info .username a{min-width:0}
.flipnote-item-info .username a{overflow:hidden;text-overflow:ellipsis}
.flipnote-item-info .username .os-add,.flipnote-item-info .username img{flex:none}
.os-quiet{opacity:.75;font-size:.85em}
.os-empty{padding:1rem;margin:0;text-align:center}
.os-gap{gap:.6rem;align-items:center}
.os-up{color:#3fb950}.os-down{color:#f47067}
.os-rank{display:inline-block;padding:0 .5em;border-radius:1em;background:#f2c744;color:#3d2f00;font-size:.8em;font-weight:700;white-space:nowrap}
.os-plus{display:inline;vertical-align:middle;margin:0 3px}
.os-notice{padding:.7rem 1rem;margin:.5rem 0;border:3px solid var(--theatre-primary,#3488bc);border-radius:16px;background:#fffaf4;color:#222}
html{scroll-padding-top:5rem}
body:not(.os-plain){padding-top:0!important}
body:not(.os-plain)>.navbar.fixed-top{position:sticky;margin-bottom:16px}
@media (max-width:575px){body:not(.os-plain)>.navbar.fixed-top{margin-bottom:0}}
.os-filters{display:flex;flex-wrap:wrap;gap:.4rem;align-items:center;margin:.3rem 0}
.os-filters{--ugodropdown-text:#333}
.os-filters option{color:#222;background:#fffaf4}
.os-pager{flex-wrap:wrap;margin:.4rem 0}
.os-input{width:100%;padding:.45rem .8rem;border:3px solid var(--theatre-primary,#3488bc);border-radius:16px;background:#fffaf4;color:#222;font:inherit}
.os-find{width:auto;flex:1 1 12rem;max-width:22rem}
.os-scroll{overflow-x:auto}
.os-table,.os-history table{width:100%;border-collapse:collapse}
.os-table td,.os-table th,.os-history td,.os-history th{padding:.35rem .6rem;border-top:1px solid #8884;text-align:left;vertical-align:middle}
.os-history td{font-variant-numeric:tabular-nums;white-space:nowrap}
.os-history summary,.os-stars summary{cursor:pointer}
.os-stamp .os-history{margin-top:.4rem}
.os-actions{white-space:nowrap;text-align:right}
.os-actions .ugobtn,.os-queue .ugobtn{padding:.2rem .6rem;font-size:.85rem;border-width:2px}
.os-table th,.os-table td:first-child{white-space:nowrap}
.ugobtn>i:first-child{margin-right:.3em}
.profile-shelf-creator-list li{position:relative}
.profile-shelf-creator-list .os-add{position:absolute;top:0;right:0;width:24px;height:24px;border-radius:50%;background:#fffaf4;color:#333;opacity:.9}
.os-face{width:36px;height:36px;border-radius:6px;object-fit:cover}
.os-queue{list-style:none;margin:0 0 .6rem;padding:0}
.os-queue li{padding:.35rem 0;border-top:1px solid #8884;overflow-wrap:anywhere}
.os-queue li:first-child{border-top:0}
.os-queue .os-line{display:flex;align-items:center;gap:.6rem;cursor:grab}
.os-line>div{flex:1;min-width:0}
.os-tools{flex:none;display:flex}
.os-tools .os-add,.os-tools .os-gone{display:block;width:1.9rem;height:1.9rem;padding:0;font-size:.9rem;opacity:.8}
.os-line.os-dragged{opacity:.4}
.os-line.os-above{box-shadow:0 -3px 0 #ffb347}
.os-line.os-below{box-shadow:0 3px 0 #ffb347}
@media (max-width:600px){.os-queue .os-line{flex-wrap:wrap;gap:0}.os-line>div{flex:1 0 100%}.os-tools{margin-left:auto}}
.os-ways{list-style:disc;margin:0;padding-left:1.4rem}
.os-ways li{padding:.15rem 0}
.os-choose{display:inline-block;margin:0 .3rem .5rem 0}
.os-bar{height:12px;margin:.3rem 0;border-radius:6px;overflow:hidden;background:#8884}
.os-bar span{display:block;height:100%;background:var(--theatre-primary,#3488bc)}
.os-channels{list-style:none;margin:0;padding:0}
.os-channels li{display:flex;align-items:center;gap:.45rem;padding:.2rem 0}
.os-channels .channel-icon{width:24px;height:24px}
.os-channel{display:flex;align-items:center;justify-content:center;gap:8px}
.os-channel img{width:20px;height:20px;border-radius:3px;margin:0}
.os-channel-head{display:flex;gap:.8rem;align-items:center}
.os-channel-head img{width:64px;height:64px}
.os-details-avatar{width:64px;height:64px;margin-right:.7rem;object-fit:cover}
.os-details-name{font-size:1.1em}
.os-save{display:flex;flex-direction:column;gap:.2rem}
.os-player{position:relative;height:auto!important;min-height:0!important;padding:0!important;aspect-ratio:auto!important;background:none}
.os-player [data-view][hidden]{display:none}
.os-player .os-still,.os-embed .os-still{display:block;width:100%;aspect-ratio:4/3;background:#fff;object-fit:contain;image-rendering:pixelated}
.os-embed{background:#000}
.rich-player-actions.os-spread{justify-content:space-between;gap:.8rem}
.news-article-layout{max-width:1100px}
.news-article-layout a:not(.ugobtn):not(.rich-channel-card),.news-article-layout .os-add{color:#1d6fa5!important}
.news-article-layout .os-stars{color:#333}
.os-player flipnote-player{display:block;width:100%;--flipnote-player-control-bg:#fffaf4}
.os-switch{margin-top:.8rem;flex-wrap:wrap}
.os-title{width:100%}
.os-stars ul{list-style:none;margin:.4rem 0 0;padding:0;display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:.3rem .8rem}
.os-stars li{display:flex;align-items:center;gap:.4rem;min-width:0;overflow-wrap:anywhere}
.os-stars li img{width:28px;height:28px;border-radius:4px;object-fit:cover;flex:none}
.os-stars li .star-span{margin-left:auto}
.os-comment-stars{margin-top:.4rem;font-size:.9em}
.os-mini-star{width:14px;height:14px}
.os-one{justify-content:center;padding:0}
.os-family{list-style:none;margin:0;padding:0}
.os-family li{display:flex;align-items:center;gap:.6rem;padding:.25rem .5rem}
.os-family .rec-thumbnail{width:80px;height:60px;object-fit:cover;border-radius:6px}
.os-here{outline:3px solid var(--theatre-primary,#3488bc);border-radius:12px}
.search-rail__item,.search-rail__item:hover,.search-section__more,.search-section__more:hover{color:inherit!important}
.search-rail__item:hover{background:#ffffff26}
.search-rail__item--active,.search-rail__item--active:hover{background:var(--theatre-primary,#3488bc);color:#fff!important}
.os-spread{display:flex;justify-content:space-between}
.os-ranking{grid-template-columns:auto 44px 1fr!important}
.os-ranking .rank-badge{width:auto;min-width:44px;padding:0 .5em;border-radius:18px;font-size:14px}
.os-ranking-list{padding:8px}
.ranking-thumb img{width:100%;height:100%;object-fit:cover}
.os-columns .os-ranking-list{display:grid;grid-template-columns:repeat(auto-fill,minmax(270px,1fr));gap:4px}
.os-columns .ranking-item{margin-top:0!important}
.widget.os-columns{padding:4px;border-radius:14px}
.os-preview{position:absolute;pointer-events:none;object-fit:cover;background:#fff}
.os-more{margin:.2rem .2rem .6rem;padding:.4rem .7rem;border-radius:12px;background:#8882}
.os-more .ugobtn,.os-stamp .ugobtn{padding:.1rem .5rem;font-size:.85rem;border-width:2px}
.os-ask{padding:.6rem .8rem!important;margin-bottom:.4rem;border:3px solid var(--theatre-primary,#3488bc)!important;border-radius:16px;background:#fffaf4;color:#222}
.os-ask .ugobtn{margin-bottom:.3rem}
.os-ask a.theme-link{color:#1f6694!important;text-decoration:underline}
.os-pick{display:inline-block;position:relative;vertical-align:top;text-align:left}
.os-pick>summary{display:inline-block;list-style:none;cursor:pointer}
.os-pick>summary::-webkit-details-marker{display:none}
.os-pick>form{position:absolute;top:100%;left:0;z-index:30;width:max-content;min-width:15rem;max-width:min(24rem,88vw);margin:.5rem 0 0;padding:.6rem .8rem;white-space:normal;
 border:3px solid var(--theatre-primary,#3488bc);border-radius:16px;background:#fffaf4;color:#222;box-shadow:0 6px 18px #0006}
.os-pick[open]>.ugobtn,.os-pick[open]>.ugobtn:hover{background:#dcebf3;background:color-mix(in srgb,var(--theatre-primary,#3488bc) 16%,#fff);color:#000}
.os-lifted{position:relative;z-index:20;overflow:visible!important}
/* In a bar of joined buttons they stay joined, and what one opens hangs below the bar. */
.ugobtn-group:not(.os-pager){position:relative}
.ugobtn-group>.os-pick{display:flex;position:static}
.ugobtn-group>.os-pick+.os-pick,.ugobtn-group>.os-pick+.ugobtn{margin-left:-3px}
.ugobtn-group>.os-pick>.ugobtn{display:inline-flex;align-items:center;justify-content:center;border-radius:0}
.ugobtn-group>.os-pick:first-child>.ugobtn{border-radius:16px 0 0 16px}
.ugobtn-group>.os-pick:last-child>.ugobtn{border-radius:0 16px 16px 0}
.ugobtn-group>.os-pick>form{left:auto;right:0}
.ugobtn-group>.os-pick>form .ugobtn{border-radius:16px}
.profile-sort-actions .follow-button>.ugobtn-group{align-items:stretch}
.profile-sort-actions .follow-button .ugobtn-group .ugobtn{font-size:16px;white-space:nowrap}
.os-narrow{display:none!important}
@media (max-width:575px){.profile-sort-actions .follow-button .ugobtn-group .ugobtn{padding:6px 7px}
.os-narrow{display:inline-block!important}.os-wide{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}}
.profile-head{overflow:visible}
@media (min-width:576px){.profile-head #profile-wrapper{border-radius:12px 12px 0 0}}
/* A wide table moves sideways on a small screen, which would cut a hanging one off. */
@media (min-width:1200px){.os-scroll.os-hangs{overflow:visible}}
@media (max-width:1199px){.os-table .os-pick[open]~*{vertical-align:top}.os-table .os-pick>form{position:static;max-width:17rem;box-shadow:none}}
.os-choice{display:block;margin:.15rem 0;cursor:pointer;color:inherit}
.os-choices{margin:.5rem 0 0}
.os-choose{display:block;float:none;width:100%;list-style:none;margin:0 0 .6rem;padding:0;max-height:16rem;overflow-y:auto}
.os-choose li{display:block;float:none;width:auto;padding:.15rem 0;border:0}
.os-choose+.ugobtn{clear:both}
.os-choose label{margin:0;cursor:pointer}
.os-choose li[hidden]{display:none}
.os-pick>form .os-choose{max-height:14rem}
.os-pick .os-input{border-radius:10px}
.os-faces{display:flex;flex-wrap:wrap;gap:.25rem;align-items:center;margin-bottom:.4rem}
.os-note{white-space:pre-line;overflow-wrap:anywhere}
.os-members{list-style:none;margin:0 0 .6rem;padding:0;max-height:28rem;overflow-y:auto}
.os-members li{display:flex;align-items:center;gap:.6rem;padding:.25rem 0}
.os-members li>div{flex:1;min-width:0;overflow-wrap:anywhere;line-height:1.25}
.os-members li>.os-add{flex:none;width:1.9rem;height:1.9rem;font-size:.9rem}
#os-chosen:not([hidden]){position:fixed;left:50%;bottom:1rem;transform:translateX(-50%);z-index:1040;display:flex;flex-wrap:wrap;gap:.5rem;align-items:center;justify-content:center;
 width:max-content;max-width:calc(100vw - 1rem);padding:.6rem .9rem;border:3px solid var(--theatre-primary,#3488bc);border-radius:16px;background:#fffaf4;color:#222;box-shadow:0 4px 18px #0006}
#os-chosen .os-input{width:auto;max-width:14rem}
#os-chosen [hidden]{display:none}
#os-chosen :disabled{opacity:.5;cursor:default}
.os-choosing{padding-bottom:7rem}
.os-choosing [data-flipnote],.os-choosing [data-creator]{position:relative;cursor:pointer}
.os-choosing [data-flipnote] a,.os-choosing [data-creator] a{pointer-events:none}
.os-tick{position:absolute;top:.3rem;left:.3rem;z-index:5;margin:0;line-height:0;padding:.3rem;border-radius:8px;background:#fffaf4;box-shadow:0 1px 4px #0008;cursor:pointer}
.os-tick input{width:1.2rem;height:1.2rem;margin:0;cursor:pointer}
.os-picked{outline:3px solid #ffb347;outline-offset:2px;border-radius:12px}
.os-rest{font-weight:600}
.os-on-title,.os-on-title:hover{color:#fff!important}
.os-shelf-add{position:sticky;left:0;display:inline-block;padding:.4rem .75rem 0}
.profile-shelf-items{scrollbar-width:thin}
.playlist-flipnote:not([data-href]){cursor:default;opacity:.7}
.playlist-flipnote .thumb,.playlist-flipnote-thumb{object-fit:cover}
#playlist-current{outline:3px solid var(--theatre-primary,#3488bc)}
.os-spin .fa-sync-alt{animation:os-spin 2s linear infinite}
@keyframes os-spin{to{transform:rotate(360deg)}}
@media (prefers-reduced-motion:reduce){.os-spin .fa-sync-alt{animation:none}}
body.os-drop::after{content:"Drop the file to add it";position:fixed;inset:1rem;z-index:2000;display:grid;place-items:center;font-size:2rem;
 border:4px dashed var(--theatre-primary,#3488bc);border-radius:24px;background:#fffaf4e8;color:#222}
.theatre-footer .footer-left{max-width:30rem}

/* Before the first creator is archived there are no Sudomemo styles yet. */
.os-plain{margin:0;padding:4.5rem 1rem 1rem;font:16px/1.5 system-ui,sans-serif;background:#dcebf7;color:#1d2733}
.os-plain>.row{max-width:60rem;margin:0 auto}
.os-plain .navbar{position:fixed;inset:0 0 auto;background:#3488bc;z-index:9}
.os-plain .navbar .container-fluid{max-width:60rem;margin:0 auto;display:flex;padding:.6rem 1rem}
.os-plain .navbar-brand::after{content:"Offline Sudomemo";color:#fff;font-weight:700}
.os-plain .navbar-brand{text-decoration:none;margin-right:1.5rem}
.os-plain .navbar-toggler{display:none}
.os-plain .navbar-nav{list-style:none;display:flex;flex-wrap:wrap;gap:1rem;margin:0;padding:0}
.os-plain .navbar-collapse{display:flex;flex:1;justify-content:space-between;flex-wrap:wrap}
.os-plain .nav-link{color:#fff;text-decoration:none}
.os-plain .card{margin:0 0 1rem;border:2px solid #3488bc;border-radius:16px;overflow:hidden;background:#fff}
.os-plain .card-header{padding:.6rem 1rem;background:#3488bc;color:#fff;font-weight:700}
.os-plain .card-body{padding:1rem}
.os-plain .ugobtn{display:inline-block;padding:.4rem .9rem;border:3px solid #3488bc;border-radius:16px;background:#fffaf4;color:#246;font:inherit;font-weight:600;cursor:pointer;text-decoration:none}
.os-plain .float-right{float:right}
.os-plain .d-flex{display:flex}.os-plain .d-inline{display:inline}
.os-plain .mb-0{margin-bottom:0}.os-plain .mt-2{margin-top:.6rem}
.os-plain a{color:#1f6699}
.os-plain *{box-sizing:border-box}
.os-plain input[name=q]{width:min(24rem,60vw);margin-right:.5rem;padding:.5rem .9rem;border:3px solid #3488bc;border-radius:16px;background:#fffaf4;font:inherit}
.os-plain .theatre-footer{max-width:60rem;margin:2rem auto 0;font-size:.85rem}
"""

_PLAYER_CSS = """/* The video player: the measures and colours of Sudomemo's own, with the same class names, so that the
   saved styles, which come after these, give it their theme. */
.player [hidden]{display:none!important}
.no-select{-webkit-user-select:none;user-select:none}
.player{width:100%;box-sizing:border-box}
.player *{box-sizing:inherit}
.player__stage{position:relative;width:100%;height:auto;overflow:hidden;cursor:pointer}
.player__video{display:block;width:100%;height:auto;margin:0;overflow:hidden;aspect-ratio:4/3;background:#fff}
.player--ready .player__video{pointer-events:none}
.player__stage .play-btn{position:absolute;left:50%;top:50%;width:100px;height:100px;transform:translate(-50%,-50%);line-height:1;text-align:center;color:#eaeaea;background-color:rgba(255,255,255,.4);border-radius:50px;transition:all .2s ease}
.player__stage:hover .play-btn{color:#000;background-color:rgba(255,255,255,.8)}
.play-btn::after{content:"\\F04B";display:inline-block;padding:20px 0 0 10px;font-family:"Font Awesome 6 Pro","Font Awesome 5 Pro","Font Awesome 6 Free",sans-serif;font-weight:900;font-size:60px;font-style:normal;-webkit-font-smoothing:antialiased}
.player__scrubber{position:relative;height:5px;background:#d3d3d9;cursor:pointer;touch-action:none}
.player__scrubber:hover,.player__scrubber:active,.player__scrubber.is-active{height:15px;margin-top:-10px;transition:.1s}
.scrubber__track__played{position:absolute;left:0;top:0;bottom:0;background:#8c0;pointer-events:none}
.scrubber__track__handle{position:absolute;top:0;bottom:0;display:block;width:18px;height:18px;margin:-1px -9px;border:3px solid #fff;border-radius:9px;box-shadow:0 0 3px rgba(0,0,0,.5);background-color:#8c0;opacity:0;transform:scale(.3);transition:transform .1s,opacity .2s;z-index:100}
.player__scrubber:hover .scrubber__track__handle,.player__scrubber.is-active .scrubber__track__handle{transform:scale(1);opacity:1}
.player__controls{position:relative;height:40px;line-height:40px;background:#f1f1f1;color:#8c0;z-index:3}
.player__controls .controls__group{position:absolute;top:0;bottom:0;margin:0;padding:0;list-style:none;line-height:inherit}
.player__controls .controls__group--left{left:5px}
.player__controls .controls__group--right{right:5px}
.player__controls .controls__icon{display:inline-block;width:32px;font-size:1.5em;text-align:center;cursor:pointer}
.player__controls .controls__icon:focus-visible{outline:2px solid currentColor;outline-offset:-4px}
.player__controls .controls__frameCounter{font-size:16px;vertical-align:top}
.controls__volume-wrapper{position:relative;display:inline-block}
.volume-slider-container{position:absolute;bottom:100%;left:10%;display:flex;justify-content:center;width:28px;height:120px;padding:10px 6px 6px;border:1px solid var(--sudoplayer-volume-container-border,transparent);border-radius:6px;box-shadow:0 0 3px rgba(0,0,0,.5);background-color:var(--sudoplayer-volume-container,#f1f1f1);opacity:0;pointer-events:none;transition:opacity .2s ease}
.volume-slider-container.visible{opacity:1;pointer-events:auto}
.volume-slider-track{position:relative;width:10px;height:100%;border-radius:50px;background:var(--sudoplayer-volume-track,#d3d3d9);cursor:pointer;touch-action:none}
.volume-slider-fill{position:absolute;bottom:0;width:100%;border-radius:50px;background-color:var(--sudoplayer-volume-fill,#8c0)}
.volume-slider-handle{position:absolute;left:50%;bottom:80%;width:16px;height:16px;margin:-1px -8px;border:3px solid #fff;border-radius:9px;box-shadow:0 0 3px rgba(0,0,0,.5);background-color:var(--sudoplayer-volume-handle,var(--sudoplayer-volume-fill,#8c0))}
"""

_APP_JS = """"use strict";
const one = (selector, root = document) => root.querySelector(selector);
const all = (selector, root = document) => [...root.querySelectorAll(selector)];

// Menus apply as soon as something is chosen; empty choices stay out of the address.
const apply = form => {
  all("select, input", form).forEach(field => { if (!field.value) field.disabled = true; });
  form.submit();
};
document.addEventListener("change", event => { if (event.target.matches("select[data-submit]")) apply(event.target.form); });
document.addEventListener("submit", event => {
  if (event.target.matches(".os-filters")) { event.preventDefault(); apply(event.target); }
});
window.addEventListener("pageshow", () => all(".os-filters :disabled").forEach(field => { field.disabled = false; }));
all("[data-menu]").forEach(button => button.addEventListener("click", () => one(".navbar-collapse").classList.toggle("show")));

// Flipnotes in lists play while the mouse is on them.
let preview = null;
const endPreview = () => { if (preview) { preview.remove(); preview = null; } };
document.addEventListener("mouseover", event => {
  const image = event.target.closest && event.target.closest("img[data-video]");
  if (!image) return;
  endPreview();
  const video = preview = document.createElement("video");
  Object.assign(video, {src: image.dataset.video, muted: true, loop: true, playsInline: true, className: "os-preview"});
  Object.assign(video.style, {left: image.offsetLeft + "px", top: image.offsetTop + "px", width: image.offsetWidth + "px",
                              height: image.offsetHeight + "px", borderRadius: getComputedStyle(image).borderRadius, visibility: "hidden"});
  video.addEventListener("playing", () => { video.style.visibility = "visible"; });
  (image.offsetParent || image.parentNode).append(video);
  image.addEventListener("mouseleave", endPreview, {once: true});
  setTimeout(() => { if (preview === video) video.play().catch(() => {}); }, 250);
});

// The video player: the controls of Sudomemo's own, with filmstrip mode to go through a Flipnote frame by frame.
const SPEEDS = {1: .5, 2: 1, 3: 2, 4: 4, 5: 6, 6: 12, 7: 20, 8: 30};  // Flipnote Studio's speeds, in frames per second
const setUp = root => {
  const video = one("video", root), stage = one(".player__stage", root), hold = 1 / (SPEEDS[root.dataset.speed] || 12);
  const make = (tag, look, parent) => { const node = document.createElement(tag); node.className = look; if (parent) parent.append(node); return node; };
  const button = (group, action) => {
    const item = make("li", "controls__icon", group);
    make("i", "", item);
    item.tabIndex = 0;
    item.setAttribute("role", "button");
    item.addEventListener("click", action);
    item.addEventListener("keydown", event => { if (event.key === "Enter" || event.key === " ") { event.preventDefault(); action(event); } });
    return item;
  };
  const show = (item, look, title) => { item.firstChild.className = look; item.title = title; item.setAttribute("aria-label", title); };
  const drag = (area, move) => area.addEventListener("pointerdown", event => {
    if (event.button) return;
    event.preventDefault();
    area.setPointerCapture(event.pointerId);
    area.classList.add("is-active");
    document.body.classList.add("no-select");
    move(event);
    const end = () => { area.removeEventListener("pointermove", move); area.classList.remove("is-active"); document.body.classList.remove("no-select"); area.dispatchEvent(new Event("dragged")); };
    area.addEventListener("pointermove", move);
    ["pointerup", "pointercancel"].forEach(name => area.addEventListener(name, end, {once: true}));
  });
  let filmstrip = false, frame = 1, before = 1, started = false;
  const length = () => Number.isFinite(video.duration) ? video.duration : 0;
  const frames = () => Math.max(1, Number(root.dataset.frames) || Math.round(length() / hold));

  video.controls = false;
  root.classList.add("player--ready");
  const big = make("div", "play-btn", stage), scrubber = make("div", "player__scrubber", root);
  const played = make("span", "scrubber__track__played", scrubber), handle = make("span", "scrubber__track__handle", scrubber);
  scrubber.setAttribute("role", "progressbar");
  const controls = make("div", "player__controls no-select", root);
  const left = make("ul", "controls__group controls__group--left", controls), right = make("ul", "controls__group controls__group--right", controls);
  const play = button(left, () => toggle()), previous = button(left, () => step(-1)), next = button(left, () => step(1));
  const counter = make("span", "controls__frameCounter", left);
  show(previous, "fa fa-chevron-left", "Previous frame");
  show(next, "fa fa-chevron-right", "Next frame");
  counter.title = "Current frame";
  if ("original" in root.dataset) show(button(right, () => { const other = one('[data-show="ppm"]', root.closest(".card-body")); if (other) other.click(); }), "fa-solid fa-brush", "Disable Memo+ (shows the original Flipnote)");
  const mode = button(right, () => { filmstrip ? leave() : enter(); }), loop = button(right, () => { video.loop = !video.loop; refresh(); });
  const volume = button(right, event => { if (event.target.closest(".volume-slider-container")) return; loudness(video.volume && !video.muted ? 0 : before || 1); });
  volume.classList.add("controls__volume-wrapper");
  const box = make("div", "volume-slider-container", volume), track = make("div", "volume-slider-track", box);
  const fill = make("div", "volume-slider-fill", track), knob = make("div", "volume-slider-handle", track);

  const place = share => { played.style.width = share + "%"; handle.style.left = Math.min(share, 99) + "%"; };
  const refresh = () => {
    const quiet = video.muted || !video.volume, loud = quiet ? 0 : video.volume;
    play.hidden = filmstrip;
    [previous, next, counter].forEach(part => { part.hidden = !filmstrip; });
    big.hidden = started || filmstrip;
    show(play, video.paused ? "fa fa-play" : "fa fa-pause", video.paused ? "Play" : "Pause");
    show(mode, filmstrip ? "fas fa-video" : "fad fa-film-alt", filmstrip ? "Switch to playback mode" : "Switch to filmstrip mode");
    show(loop, "far " + (video.loop ? "fa-repeat" : "fa-arrow-to-right"), video.loop ? "Play once" : "Loop");
    show(volume, "fas " + (quiet ? "fa-volume-mute" : loud < .5 ? "fa-volume-down" : "fa-volume-up"), "Volume");
    counter.textContent = `${frame} / ${frames()}`;
    fill.style.height = 100 * loud + "%";
    knob.style.bottom = 90 * loud + "%";
  };
  const follow = () => {
    if (!filmstrip && length()) place(100 * video.currentTime / length());
    if (!video.paused) requestAnimationFrame(follow);
  };
  const go = wanted => {  // the middle of a frame, because its first moment may still count as the one before
    frame = Math.min(Math.max(wanted, 1), frames());
    video.currentTime = Math.min((frame - .5) * hold, Math.max(0, length() - .001));
    place(frames() > 1 ? 100 * (frame - 1) / (frames() - 1) : 100);
    refresh();
  };
  const step = by => {
    if (!filmstrip) return;
    const wanted = frame + by;
    go(wanted < 1 ? (video.loop ? frames() : 1) : wanted > frames() ? (video.loop ? 1 : frames()) : wanted);
  };
  const enter = () => { video.pause(); filmstrip = started = true; go(Math.floor(video.currentTime / hold + .001) + 1); };
  const leave = () => { filmstrip = false; refresh(); };
  const toggle = () => {
    if (filmstrip) return;
    if (video.paused) video.play().catch(() => {}); else video.pause();
  };
  const loudness = wanted => {
    const level = Math.min(1, Math.max(0, wanted));
    if (level) before = level; else before = video.volume || before;
    video.volume = level;
    video.muted = !level;
    localStorage.setItem("playerVolume", level.toFixed(2));
    refresh();
  };

  stage.addEventListener("click", toggle);
  drag(scrubber, event => {
    const area = scrubber.getBoundingClientRect(), share = Math.min(1, Math.max(0, (event.clientX - area.left) / area.width));
    if (!length()) return;
    if (filmstrip) go(Math.round(share * (frames() - 1)) + 1);
    else { video.currentTime = length() * Math.min(share, video.loop ? .999 : 1); place(100 * share); }
  });
  drag(track, event => { const area = track.getBoundingClientRect(); loudness((area.bottom - event.clientY) / area.height); });
  volume.addEventListener("pointerenter", event => { if (event.pointerType === "mouse") box.classList.add("visible"); });
  volume.addEventListener("pointerleave", () => { if (!track.classList.contains("is-active")) box.classList.remove("visible"); });
  track.addEventListener("dragged", () => { if (!volume.matches(":hover")) box.classList.remove("visible"); });
  video.addEventListener("play", () => { if (filmstrip) leave(); started = true; refresh(); follow(); });
  ["pause", "loadedmetadata", "volumechange", "loopchange"].forEach(name => video.addEventListener(name, refresh));
  video.addEventListener("ended", () => place(100));
  if ("keys" in root.dataset) document.addEventListener("keydown", event => {
    const by = {ArrowLeft: -1, ArrowRight: 1}[event.key];
    if (!by || !filmstrip || root.closest("[hidden]") || event.altKey || event.ctrlKey || event.metaKey || event.target.closest("input, select, textarea")) return;
    event.preventDefault();
    step(by);
  });
  const kept = parseFloat(localStorage.getItem("playerVolume"));
  if (kept >= 0 && kept <= 1) { video.volume = kept; video.muted = !kept; }
  refresh();
};
all(".player").forEach(setUp);

// The original Flipnote or its video.
all("[data-player]").forEach(player => {
  const buttons = all("[data-show]", player.parentNode);
  const show = kind => {
    all("[data-view]", player).forEach(view => {
      view.hidden = view.dataset.view !== kind;
      if (view.hidden) {
        const part = one("video, flipnote-player", view);
        try { (part.player || part).pause(); } catch (error) { /* it had not started yet */ }
      }
    });
    buttons.forEach(button => button.classList.toggle("ugobtn-current", button.dataset.show === kind));
  };
  buttons.forEach(button => button.addEventListener("click", () => { show(button.dataset.show); localStorage.setItem("playerView", button.dataset.show); }));
  if (buttons.length) show((buttons.find(button => button.dataset.show === localStorage.getItem("playerView")) || buttons[0]).dataset.show);
});

// Lists where the whole line can be clicked.
document.addEventListener("click", event => {
  const line = event.target.closest("[data-href]");
  if (line && !event.target.closest("a, button")) location.href = line.dataset.href;
});

// Choosing several Flipnotes or creators of a list, to put them into a group or take them out.
const chosen = one("#os-chosen"), several = one("[data-several]");
if (chosen && several) {
  const items = all(several.dataset.several === "creator" ? "[data-creator]" : ".flipnote-list [data-flipnote]");
  const status = one("[role=status]", chosen), group = one("select", chosen), name = one("[name=name]", chosen);
  const ticks = () => all(".os-tick input");
  const refresh = () => {
    const boxes = ticks(), amount = boxes.filter(box => box.checked).length;
    boxes.forEach(box => box.closest("[data-flipnote], [data-creator]").classList.toggle("os-picked", box.checked));
    status.textContent = `${amount} chosen`;
    all("[data-needs]", chosen).forEach(button => { button.disabled = !amount; });
    one("[data-all]", chosen).textContent = amount && amount === boxes.length ? "None" : "All on this page";
    name.hidden = name.disabled = group.value !== "new";
  };
  const end = () => {
    all(".os-tick").forEach(tick => tick.remove());
    all(".os-picked").forEach(item => item.classList.remove("os-picked"));
    document.body.classList.remove("os-choosing");
    chosen.hidden = true;
    several.hidden = false;
    several.focus();
  };
  several.hidden = !items.length;
  several.addEventListener("click", () => {
    endPreview();
    items.forEach(item => {
      const label = document.createElement("label"), box = document.createElement("input");
      label.className = "os-tick";
      box.type = "checkbox";
      box.name = several.dataset.several;
      box.value = item.dataset.flipnote || item.dataset.creator;
      box.setAttribute("form", "os-chosen");
      box.setAttribute("aria-label", item.dataset.name);
      label.append(box);
      item.append(label);
    });
    document.body.classList.add("os-choosing");
    several.hidden = true;
    chosen.hidden = false;
    refresh();
    one(".os-tick input").focus({preventScroll: true});
  });
  document.addEventListener("click", event => {
    const item = !chosen.hidden && event.target.closest(".os-choosing [data-flipnote], .os-choosing [data-creator]");
    if (!item || event.target.closest(".os-tick")) return;
    const box = one(".os-tick input", item);
    if (!box) return;
    event.preventDefault();
    event.stopPropagation();
    box.checked = !box.checked;
    refresh();
  }, true);
  document.addEventListener("change", event => { if (event.target.closest(".os-tick") || event.target === group) refresh(); });
  document.addEventListener("keydown", event => { if (event.key === "Escape" && !chosen.hidden) end(); });
  one("[data-all]", chosen).addEventListener("click", () => { const boxes = ticks(), on = boxes.some(box => !box.checked); boxes.forEach(box => { box.checked = on; }); refresh(); });
  one("[data-end]", chosen).addEventListener("click", end);
}

// What a button opens hangs below it like a menu: in front of everything, inside the window, and one at a time.
const menus = () => all(".os-pick[open]");
document.addEventListener("toggle", event => {
  const menu = event.target;
  if (!menu.matches || !menu.matches(".os-pick")) return;
  const panel = menu.querySelector(":scope > form"), around = menu.closest(".card");
  if (around) around.classList.toggle("os-lifted", !!one(".os-pick[open]", around));
  panel.style.transform = "";
  if (!menu.open) return;
  menus().forEach(other => { if (other !== menu) other.open = false; });
  const box = panel.getBoundingClientRect(), wide = document.documentElement.clientWidth - 8;
  const by = box.right > wide ? wide - box.right : box.left < 8 ? 8 - box.left : 0;
  if (by && getComputedStyle(panel).position === "absolute") panel.style.transform = `translateX(${by}px)`;
}, true);
document.addEventListener("click", event => menus().forEach(menu => { if (!menu.contains(event.target)) menu.open = false; }));
document.addEventListener("keydown", event => {
  if (event.key === "Escape") menus().forEach(menu => { menu.open = false; one("summary", menu).focus(); });
});

// A long list of names to tick gets shorter while someone types.
all("[data-narrow]").forEach(field => {
  const plain = text => text.normalize("NFKD").replace(/[\\u0300-\\u036f]/g, "").toLowerCase();
  field.addEventListener("input", () => all("li", field.form).forEach(line => { line.hidden = !plain(line.textContent).includes(plain(field.value.trim())); }));
  field.addEventListener("keydown", event => { if (event.key === "Enter") event.preventDefault(); });
});

// Archiving progress, on every page.
const job = one(".os-job"), queue = one("#os-queue"), unread = one("#os-comments"), library = one("[data-library]");
const typing = () => one(".os-pick[open]") || all("textarea, input.os-input").some(field => field.value) || one(".os-choose input[type=checkbox]:not(:checked)") || /^(INPUT|TEXTAREA)$/.test(document.activeElement.tagName);
let finished = library ? library.dataset.library : "", timer = 0;
let dragged = null, mine = false;  // a line of the list that is being moved; and whether a change came from this page
let pressed = false;  // buttons stay where they are while someone is pressing one
window.addEventListener("pointerdown", () => { pressed = true; }, true);
["pointerup", "pointercancel", "blur"].forEach(name => window.addEventListener(name, () => { setTimeout(() => { pressed = false; }, 50); }, true));
const place = (box, html) => {
  if (box && html !== undefined && box.shown !== html && !pressed && !dragged && !one(":focus-visible", box)) {
    const off = new Set(all("input[type=checkbox]:not(:checked)", box).map(tick => tick.value)), list = one(".os-choose", box), top = list ? list.scrollTop : 0;
    box.innerHTML = box.shown = html;  // what someone has unticked stays so
    all("input[type=checkbox]", box).forEach(tick => { tick.checked = !off.has(tick.value); });
    if (top && one(".os-choose", box)) one(".os-choose", box).scrollTop = top;
  }
};
const poll = async () => {
  let wait = 10000;
  if (!document.hidden) {
    try {
      const state = await (await fetch("/api/status" + (library ? "?found=1" : unread ? "?comments=" + unread.dataset.flipnote : ""), {cache: "no-store"})).json();
      if (job) {
        job.hidden = !state.label;
        one("span", job).textContent = state.label;
        job.classList.toggle("os-spin", state.busy);
      }
      place(queue, state.queue);
      const back = () => one("[name=next]", unread || document), next = unread && back() && back().value;
      place(unread, state.comments);
      if (next && back()) back().value = next;  // so that a button returns to the same playlist or order
      place(one("#os-found"), state.found);
      if (mine) { finished = state.finished; mine = false; }
      if (library && finished !== state.finished && !typing() && !dragged) location.reload();
      if (state.busy) wait = 2000;
    } catch (error) { wait = 30000; }
  }
  clearTimeout(timer);
  timer = setTimeout(poll, wait);
};
poll();
document.addEventListener("visibilitychange", () => { if (!document.hidden) poll(); });

// The list of jobs: its buttons and dragging, without loading the page again.
if (queue) {
  const change = async what => {
    const form = new URLSearchParams(new FormData(one("#os-line")));
    form.set("do", what);
    try { await fetch("/archive/line", {method: "POST", body: form, redirect: "manual"}); } catch (error) { return; }
    document.activeElement.blur();
    pressed = false;
    mine = true;
    await poll();
    const [step, id] = what.split(":"), again = {pause: "resume", resume: "pause"}[step] || step;
    const button = one(`button[value="${again}:${id}"]`, queue);
    if (button) button.focus({preventScroll: true, focusVisible: false});
  };
  queue.addEventListener("submit", event => {
    if (event.target.id === "os-line" && event.submitter) { event.preventDefault(); change(event.submitter.value); }
  });
  const under = event => {
    const line = event.target.closest && event.target.closest("[data-job]");
    return dragged && line && line !== dragged && line.dataset.lane === dragged.dataset.lane ? line : null;
  };
  const upper = (event, line) => { const box = line.getBoundingClientRect(); return event.clientY < box.top + box.height / 2; };
  const clear = () => all(".os-above, .os-below", queue).forEach(line => line.classList.remove("os-above", "os-below"));
  queue.addEventListener("dragstart", event => {
    const line = event.target.closest && event.target.closest("[data-job]");
    if (!line) return;
    dragged = line;
    line.classList.add("os-dragged");
    event.dataTransfer.effectAllowed = "move";
    event.dataTransfer.setData("text/plain", "");
  });
  queue.addEventListener("dragover", event => {
    const line = under(event);
    clear();
    if (!line) return;
    event.preventDefault();
    line.classList.add(upper(event, line) ? "os-above" : "os-below");
  });
  queue.addEventListener("drop", event => {
    const line = under(event);
    if (!line) return;
    event.preventDefault();
    const what = `${upper(event, line) ? "before" : "after"}:${dragged.dataset.job}:${line.dataset.job}`;
    dragged = null;
    change(what);
  });
  queue.addEventListener("dragend", event => { clear(); event.target.classList.remove("os-dragged"); dragged = null; });
}

// Libraries and .S2R files can be dropped on any page.
const say = text => {
  let box = one("#os-drop-note");
  if (!box) {
    box = document.createElement("div");
    box.id = "os-drop-note";
    box.className = "os-notice";
    const row = document.createElement("div"), column = document.createElement("div");
    row.className = "row";
    column.className = "col-md-12 px-0";
    column.append(box);
    row.append(column);
    one("body > .navbar").after(row);
  }
  box.textContent = text;
  box.scrollIntoView({block: "center"});
};
const copy = (file, address, token) => new Promise(done => {
  const request = new XMLHttpRequest();
  request.open("POST", address);
  request.setRequestHeader("X-Token", token);
  request.upload.onprogress = event => say(`Copying ${file.name}: ${Math.round(100 * event.loaded / Math.max(1, event.total))}%`);
  request.onload = () => { if (request.status === 200) done(JSON.parse(request.responseText).next); else { say(request.responseText); done(""); } };
  request.onerror = () => { say("The file could not be copied. Is the program still running?"); done(""); };
  request.send(file);
});
const send = async file => {  // it asks first, because a "no" in the middle of a copy would not arrive
  const address = "/library/upload?name=" + encodeURIComponent(file.name), token = one("#os-add [name=token]").value;
  try {
    const answer = await fetch(`${address}&size=${file.size}`, {method: "POST", headers: {"X-Token": token}});
    if (!answer.ok) { say(await answer.text()); return ""; }
  } catch (error) { say("The program does not answer. Is its window still open?"); return ""; }
  return copy(file, address, token);
};
window.addEventListener("dragover", event => {
  if ([...event.dataTransfer.types].includes("Files")) { event.preventDefault(); document.body.classList.add("os-drop"); }
});
window.addEventListener("dragleave", event => { if (!event.relatedTarget) document.body.classList.remove("os-drop"); });
window.addEventListener("drop", async event => {
  if (![...event.dataTransfer.types].includes("Files")) return;
  event.preventDefault();
  document.body.classList.remove("os-drop");
  const isFolder = item => { const entry = item.webkitGetAsEntry && item.webkitGetAsEntry(); return entry && entry.isDirectory; };
  if ([...event.dataTransfer.items].some(isFolder)) { say("That is a folder. Open My library and use “Choose the folder…” for it."); return; }
  let next = "";
  for (const file of [...event.dataTransfer.files]) {
    next = await send(file);
    if (!next) return;
  }
  if (next) location.href = next;
});

// A playlist beside the player: when Autoplay is on, the next Flipnote starts by itself, as on Sudomemo.
const auto = one("#autoplay-toggle");
if (auto) {
  const players = all("[data-view] video, [data-view] flipnote-player"), list = one("#playlist-flipnotes"), current = one("#playlist-current");
  const on = () => localStorage.getItem("os-autoplay") === "yes";
  const refresh = () => {
    auto.classList.toggle("autoplay-enabled", on());
    auto.setAttribute("aria-checked", String(on()));
    players.forEach(player => { if (player.tagName === "VIDEO") { player.loop = !on(); player.dispatchEvent(new Event("loopchange")); } });
  };
  const toggle = () => { localStorage.setItem("os-autoplay", on() ? "no" : "yes"); refresh(); };
  const advance = () => {
    if (!on() || !auto.dataset.following) return;
    sessionStorage.setItem("os-autostart", auto.dataset.following);
    location.href = auto.dataset.following;
  };
  auto.addEventListener("click", toggle);
  auto.addEventListener("keydown", event => { if (event.key === " " || event.key === "Enter") { event.preventDefault(); toggle(); } });
  players.forEach(player => ["ended", "loop"].forEach(name => player.addEventListener(name, advance)));
  refresh();
  if (current) list.scrollTop += current.getBoundingClientRect().top - list.getBoundingClientRect().top - 80;
  if (sessionStorage.getItem("os-autostart") === location.pathname + location.search) {
    const player = players.find(item => !item.closest("[hidden]"));
    const start = () => Promise.resolve(player.play()).catch(() => {});
    if (player && player.tagName === "VIDEO") start();
    else if (player) player.addEventListener("ready", start, {once: true});
  }
  sessionStorage.removeItem("os-autostart");
}
"""

_PICK_WINDOWS = r"""import ctypes, sys
from ctypes import POINTER, byref, c_uint, c_void_p, c_wchar_p
kind, start, title, label, pattern = sys.argv[1:6]
ole, shell, user = ctypes.OleDLL("ole32"), ctypes.OleDLL("shell32"), ctypes.WinDLL("user32")

class Filter(ctypes.Structure):
    _fields_ = [("name", c_wchar_p), ("pattern", c_wchar_p)]

def guid(text):
    found = (ctypes.c_ubyte * 16)()
    ole.CLSIDFromString(c_wchar_p(text), byref(found))
    return byref(found)

def call(item, slot, types, *values):  # one of the functions of a Windows object, by its number
    table = ctypes.cast(item, POINTER(POINTER(c_void_p))).contents
    ctypes.WINFUNCTYPE(ctypes.HRESULT, c_void_p, *types)(table[slot])(item, *values)

if hasattr(user, "SetProcessDpiAwarenessContext"):
    user.SetProcessDpiAwarenessContext(c_void_p(-4))  # sharp letters on large screens
ole.CoInitializeEx(None, 2)
window, folder, chosen, text, options = c_void_p(), c_void_p(), c_void_p(), c_void_p(), c_uint()
ole.CoCreateInstance(guid("{DC1C5A9C-E88A-4DDE-A5A1-60F82A20AEF7}"), None, 1, guid("{D57C7288-D4AD-4768-BE02-9D969532D960}"), byref(window))
call(window, 10, [POINTER(c_uint)], byref(options))
call(window, 9, [c_uint], options.value | 0x40 | (0x20 if kind == "folder" else 0x1000))
call(window, 17, [c_wchar_p], title)
if pattern:
    call(window, 4, [c_uint, c_void_p], 2, (Filter * 2)((label, pattern), ("*.*", "*.*")))
try:
    shell.SHCreateItemFromParsingName(c_wchar_p(start), None, guid("{43826D1E-E718-42EE-BC55-A1E261C37BFE}"), byref(folder))
    call(window, 12, [c_void_p], folder)
except OSError:
    pass  # Windows then opens the folder used last
user.CreateWindowExW.restype = c_void_p
owner = user.CreateWindowExW(0x88, "Static", title, c_uint(0x80000000), user.GetSystemMetrics(0) // 4, user.GetSystemMetrics(1) // 5,
                             0, 0, None, None, None, None)  # invisible, but keeps the window in front of the browser
try:
    call(window, 3, [c_void_p], owner)
except OSError as problem:
    if problem.winerror == -2147023673:
        sys.exit()  # Cancel was pressed
    raise
call(window, 20, [POINTER(c_void_p)], byref(chosen))
call(chosen, 5, [c_uint, POINTER(c_void_p)], 0x80058000, byref(text))
sys.stdout.buffer.write(ctypes.wstring_at(text.value).encode("utf-8"))
"""
_PICK_TK = """import sys, tkinter
from tkinter import filedialog
kind, start, title, label, pattern = sys.argv[1:6]
root = tkinter.Tk()
root.withdraw()
root.attributes("-topmost", True)
if kind == "folder":
    path = filedialog.askdirectory(parent=root, initialdir=start, title=title)
else:
    path = filedialog.askopenfilename(parent=root, initialdir=start, title=title, filetypes=[(label, pattern.split(";")), ("*", "*")])
sys.stdout.buffer.write(str(path or "").encode("utf-8"))
"""


def choose(kind: str, start: Path) -> str:
    """Let the user choose a folder, .zip or .S2R file in this computer's own window; "" when they press Cancel."""
    title, label, pattern = {"folder": ("Choose an Offline Sudomemo folder", "", ""), "zip": ("Choose the .zip of a library", "Library (.zip)", "*.zip"),
                             "s2r": ("Choose the .S2R file", "RexiMemo (.S2R)", "*.S2R;*.s2r")}[kind]
    own = [sys.executable, "-c", _PICK_WINDOWS if os.name == "nt" else _PICK_TK, kind, str(start), title, label, pattern]
    if os.name == "nt":
        ways = [own]
    elif sys.platform == "darwin":
        what = "folder" if kind == "folder" else "file"
        ways = [["osascript", "-e", "on run argv", "-e", f"POSIX path of (choose {what} with prompt (item 1 of argv) default location "
                 "(POSIX file (item 2 of argv)))", "-e", "end run", title, str(start)]]
    else:
        ways = [["zenity", "--file-selection", f"--title={title}", f"--filename={start}/", *(["--directory"] if kind == "folder" else [])],
                ["kdialog", "--title", title, "--getexistingdirectory" if kind == "folder" else "--getopenfilename", str(start)], own]
    flags = {"creationflags": subprocess.CREATE_NO_WINDOW} if os.name == "nt" else {}
    for way in ways:
        try:
            done = subprocess.run(way, capture_output=True, timeout=900, **flags)
        except (OSError, subprocess.TimeoutExpired):
            continue  # not on this computer
        if done.returncode == 0:
            return done.stdout.decode("utf-8", "replace").strip("\r\n")
        if way is not own and (sys.platform != "darwin" or b"-128" in done.stderr):
            return ""  # how these say that Cancel was pressed
    raise Problem("This computer could not show a file window. Drop the file on this page instead, or paste where it is.")


_TYPES = {".mp4": "video/mp4", ".ppm": "application/octet-stream", ".png": "image/png", ".gif": "image/gif", ".jpg": "image/jpeg",
          ".jpeg": "image/jpeg", ".webp": "image/webp", ".svg": "image/svg+xml", ".ico": "image/x-icon", ".css": "text/css; charset=utf-8",
          ".woff": "font/woff", ".woff2": "font/woff2"}
_POLICY = ("default-src 'none'; img-src 'self' data: blob:; media-src 'self' blob:; style-src 'self' 'unsafe-inline'; font-src 'self'; "
           "script-src 'self'; connect-src 'self'; form-action 'self'; base-uri 'none'; frame-ancestors 'none'")


class App:
    """What the pages and the web server share."""

    def __init__(self, library: Library, worker: Worker):
        self.library, self.worker = library, worker
        self.token = secrets.token_urlsafe(24)
        self.notices: dict[str, str] = {}
        self.looked: dict[str, dict | None] = {}  # what was inside the files that were found, so that each is opened once
        self.looking = threading.Lock()

    def look(self, kind: str) -> tuple[str, str]:
        """(styles, body class): Sudomemo's own look for a kind of page, or a plain one when nothing was archived yet."""
        for candidate in dict.fromkeys((kind, "user", "categories", "watch", "search")):
            saved = loads(clean_look(self.library.meta(f"look:{candidate}")), {})
            if saved.get("parts"):
                head = "".join(f'<link rel="stylesheet" href="{esc(part["css"])}">' if "css" in part else f'<style>{part["style"]}</style>'
                               for part in saved["parts"])
                return head, saved["body"]
        return "", "os-plain"

    def categories(self) -> dict[int, str]:
        saved = loads(self.library.meta("categories"), {})
        return {int(key): str(name) for key, name in saved.items() if str(key).isdigit()} or CATEGORY_NAMES

    @staticmethod
    def totals(db: sqlite3.Connection) -> dict:
        return {table: db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0] for table in ("creators", "flipnotes", "comments")}

    def say(self, text: str) -> str:
        """Keep a message for the next page; returns the number that page asks for it with."""
        key = secrets.token_hex(4)
        self.notices[key] = text
        for old in list(self.notices)[:-20]:
            del self.notices[old]
        return key

    def take_notice(self, key: str) -> str:
        return esc(self.notices.pop(key, "")) if key else ""

    def found(self) -> list[dict]:
        """.S2R files and other people's libraries on this computer that hold something this library does not have yet."""
        with self.library.reading() as db:
            mine = {row[0]: row[1:] for row in db.execute(
                "SELECT c.fsid, COALESCE(c.archived_at, ''), COUNT(f.id), COUNT(NULLIF(f.ppm, 0)) FROM creators c LEFT JOIN flipnotes f ON f.fsid=c.fsid GROUP BY c.fsid")}
            removed = {row[0] for row in db.execute("SELECT fsid FROM removed")}
            names = {row[0]: row[1] for row in db.execute("SELECT fsid, name FROM people")}
            queued = {row[0] for row in db.execute("SELECT target FROM queue WHERE state IN ('waiting', 'running', 'paused')")}
            here = {row[0] for row in db.execute("SELECT id FROM flipnotes")}
        added, found = set(loads(self.library.meta("added_packages"), [])), []
        with self.looking:
            for path, mark in lying_around(self.library):
                if str(path) in queued or mark in added:
                    continue
                if mark not in self.looked:
                    self.looked[mark] = self.look_into(path)
                inside = self.looked[mark]
                if inside and "owner" in inside:
                    found.append({"path": path, "owner": names.get(inside["owner"], inside["owner"]), "count": inside["count"]})
                elif inside:
                    there = [person for person in inside["creators"] if person["fsid"] not in removed]
                    new = [person["name"] for person in there if person["fsid"] not in mine]
                    newer = [person["name"] for person in there if person["fsid"] in mine and any(
                        theirs > own for theirs, own in zip((person["archived_at"], person["flipnotes"], person["originals"]), mine[person["fsid"]]))]
                    others = sum(1 for flipnote, fsid in inside["others"].items() if flipnote not in here and fsid not in removed)
                    if new or newer or others:
                        found.append({"path": path, "creators": len(inside["creators"]), "new": new, "newer": newer, "others": others,
                                      "flipnotes": sum(person["flipnotes"] for person in inside["creators"]) + len(inside["others"])})
        return found

    @staticmethod
    def look_into(path: Path) -> dict | None:
        try:
            if path.suffix.lower() == ".s2r":
                owner, manifest = read_s2r(path)
                return {"owner": owner, "count": len(manifest["flipnotes"])}
            creators, others = who_is_in(path)
            return {"creators": creators, "others": others}
        except (Problem, OSError, sqlite3.Error, ValueError):
            return None  # not what its name suggests, or not readable

    def add_path(self, text) -> str:
        """Queue a .S2R file, a library folder or a library .zip, whichever ``text`` points to."""
        path = Path(str(text).strip().strip("\"'")).expanduser()
        if not str(text).strip() or not path.exists():
            raise Problem(f"There is nothing at {path}." if str(text).strip() else "No file was chosen.")
        path = path.resolve()
        if path.is_file() and path.name != DB_NAME:
            if path.suffix.lower() in (".html", ".htm", ".txt"):
                things = things_in_file(path)
                for kind, target in things:
                    self.library.enqueue(kind, target, "part" if kind == "channel" else "")
                self.worker.wake()
                people = sum(1 for kind, _ in things if kind == "creator")
                what = plural(people, "account") if people == len(things) else plural(len(things), "item")
                return f"Archiving {what} from {path.name}."
            if path.suffix.lower() == ".s2r" or (zipfile.is_zipfile(path) and "manifest.json" in zip_names(path)):
                owner, manifest = read_s2r(path)
                self.library.enqueue("s2r", str(path))
                self.worker.wake()
                return f"Adding {plural(len(manifest['flipnotes']), 'original Flipnote')} of {owner}."
            if (zipfile.is_zipfile(path) and any(name.lower().endswith(".ppm") for name in zip_names(path))
                    and not any(name == DB_NAME or name.endswith("/" + DB_NAME) for name in zip_names(path))):
                count = sum(1 for name in zip_names(path) if name.lower().endswith(".ppm"))
                self.library.enqueue("s2r", str(path))
                self.worker.wake()
                return f"Adding {plural(count, 'original Flipnote')} from {path.name}."
            if not zipfile.is_zipfile(path) or not any(name == DB_NAME or name.endswith("/" + DB_NAME) for name in zip_names(path)):
                raise Problem(not_usable(path.name) or f"{path.name} is not the .zip of an Offline Sudomemo library, or it is damaged.")
        else:
            if path.is_dir() and not (path / DB_NAME).is_file() and any(path.rglob("*.ppm")):
                count = sum(1 for _ in path.rglob("*.ppm"))
                self.library.enqueue("s2r", str(path))
                self.worker.wake()
                return f"Adding {plural(count, 'original Flipnote')} from {path.name}."
            path = library_in(path if path.is_dir() else path.parent)
            if path == self.library.folder:
                raise Problem("That is this same library.")
        self.library.enqueue("merge", str(path))
        self.worker.wake()
        return f"Merging {path.name} into this library."

    def status(self, look: bool = False, flipnote: str = "") -> dict:
        running, rest = self.worker.running(), self.worker.resting()
        with self.library.reading() as db:
            page = Page(self, db, "/library", {})
            finished = page.finished()
            queue, found = page.queue(), page.found() if look else None
            comments = page.comment_state(flipnote) if FLIPNOTE.fullmatch(flipnote) else ""
            states = dict(db.execute("SELECT state, COUNT(*) FROM queue GROUP BY state").fetchall())
        if states.get("asking"):
            label = plural(states["asking"], "question")
        elif rest:
            label = f"Break until {datetime.fromtimestamp(rest[0]):%H:%M}"
        elif running:
            label = f"{running[0]['done']:,}/{running[0]['total']:,}" if running[0]["total"] else "Archiving"
        else:
            label = f"{states['paused']} unfinished" if states.get("paused") else ""
        return {"busy": bool(running or states.get("waiting") or states.get("running")), "label": label, "queue": queue, "finished": finished,
                **({"found": found} if look else {}), **({"comments": comments} if comments else {})}


def not_usable(name: str) -> str:
    """Why a file with this name cannot be added; "" when it may be one that can."""
    kind = os.path.splitext(name)[1].lower()
    if kind in (".zip", ".s2r", ".html", ".htm", ".txt"):
        return ""
    more = " Unpack it first, then choose the folder." if kind in (".rar", ".7z") else ""
    return f"{name} is not a .S2R file, a .zip of .ppm files, or the .zip of an Offline Sudomemo library.{more}"


def zip_names(path: Path) -> list[str]:
    with zipfile.ZipFile(path) as package:
        return package.namelist()


class Handler(BaseHTTPRequestHandler):
    server_version, sys_version, protocol_version, timeout = AGENT, "", "HTTP/1.1", 60
    app: App

    def log_message(self, *_args) -> None:
        pass

    # answering ----------------------------------------------------------

    def answer(self, status: int, body: bytes | str = b"", kind: str = "text/html; charset=utf-8", **headers) -> None:
        body = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(status)
        self.common(kind, headers.pop("cache", "no-store"))
        self.send_header("Content-Length", str(len(body)))
        for name, value in headers.items():
            self.send_header(name.replace("_", "-"), value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def common(self, kind: str, cache: str) -> None:
        for name, value in (("Content-Type", kind), ("Cache-Control", cache), ("Content-Security-Policy", _POLICY),
                            ("X-Content-Type-Options", "nosniff"), ("Referrer-Policy", "same-origin")):
            self.send_header(name, value)

    def go(self, following: str, text: str = "") -> None:
        """Back to a page of this website, with a message for it."""
        if not following.startswith("/") or following.startswith(("//", "/\\")) or any(ord(letter) < 32 for letter in following):
            following = "/library"
        address, _hash, anchor = following.partition("#")
        if text:
            address += ("&" if "?" in address else "?") + "said=" + self.app.say(text)
        self.answer(303, Location=urllib.parse.quote(address + (f"#{anchor}" if anchor else ""), safe="/?&=%@#+:,"))

    def local(self) -> bool:
        """Only this computer's own browser, asking for this address, is answered."""
        return self.headers.get("Host", "") in {f"{name}:{self.server.server_port}" for name in ("127.0.0.1", "localhost")}

    # reading --------------------------------------------------------------

    def do_GET(self) -> None:
        if not self.local():
            return self.answer(403, "Not available from other addresses.", "text/plain; charset=utf-8")
        parts = urllib.parse.urlsplit(self.path)
        path = urllib.parse.unquote(parts.path)
        try:
            if path.startswith("/files/"):
                return self.send_saved(path)
            if path == "/app.css":
                return self.answer(200, _APP_CSS, "text/css; charset=utf-8")
            if path == "/player.css":
                return self.answer(200, _PLAYER_CSS, "text/css; charset=utf-8")
            if path == "/app.js":
                return self.answer(200, _APP_JS, "text/javascript; charset=utf-8")
            if path == "/flipnote.js" and part_file(self.app.library, PLAYER):
                return self.answer(200, part_file(self.app.library, PLAYER).read_bytes(), "text/javascript; charset=utf-8", cache="max-age=3600")
            if path == "/api/ping":
                return self.answer(200, json.dumps({"app": AGENT, "library": self.app.library.meta("library_id")}), "application/json")
            if path == "/api/status":
                return self.answer(200, json.dumps(self.app.status("found" in parts.query, dict(urllib.parse.parse_qsl(parts.query)).get("comments", ""))), "application/json")
            args = {key: value for key, value in urllib.parse.parse_qsl(parts.query)}
            with self.app.library.reading() as db:
                status, page = self.show(Page(self.app, db, path, args), path, args)
            if status in (301, 302):
                return self.answer(302, Location=page)
            self.answer(status, page)
        except (ConnectionError, TimeoutError):
            self.close_connection = True
        except Exception as exc:
            import traceback
            traceback.print_exc()
            self.answer(500, f"<!DOCTYPE html><meta charset=utf-8><title>Problem</title><p>This page could not be shown: {esc(type(exc).__name__)}: {esc(exc)}"
                             "</p><p><a href='/'>Home</a></p>")

    do_HEAD = do_GET

    @staticmethod
    def show(page: Page, path: str, args: dict) -> tuple[int, str]:
        bare = path.rstrip("/") or "/"
        if bare == "/":
            return page.home() if page.creators or page.db.execute("SELECT 1 FROM flipnotes LIMIT 1").fetchone() else (302, "/library")
        if bare == "/library":
            return page.library_page()
        if bare == "/creators":
            return page.creator_list()
        if bare == "/search":
            return page.search()
        if bare == "/categories":
            return page.categories()
        if bare == "/news":
            return page.news()
        if bare == "/groups":
            return page.group_list()
        for pattern, build in (
                (r"/user/([0-9A-Fa-f]{16})(?:@DSi)?", lambda found: page.user(found.upper())),
                (r"/library/remove/([0-9A-F]{16})", page.remove_page), (r"/library/remove/channel/(\d{1,24})", page.remove_channel_page),
                (r"/watch/([0-9A-Za-z_]+)/genealogy", lambda found: page.genealogy(found.upper())),
                (r"/watch/([0-9A-Za-z_]+)", lambda found: page.watch(found.upper())),
                (r"/groups/([0-9a-f]{16})", page.group), (r"/groups/([0-9a-f]{16})/delete", page.delete_group_page),
                (r"/categories/(\d{1,4})", lambda found: page.category(int(found))),
                (r"/news/([0-9A-Za-z_-]{1,100})(?:\.html?)?", page.news_article), (r"/channel/(\d{1,24})", page.channel), (r"/playlist/(\d{1,24})", page.playlist), (r"/browse/song/(\d{1,24})", page.song)):
            match = re.fullmatch(pattern, bare)
            if match:
                return build(match.group(1))
        if bare == "/browse" or bare.startswith("/browse/"):
            sort = args.get("sort") or bare[8:]
            if bare[8:] in SORTS and "sort" not in args:
                return page.browse(bare[8:])
            query = urllib.parse.urlencode({key: value for key, value in args.items() if key != "sort"})
            return 302, f"/browse/{sort if sort in SORTS else 'hot'}" + (f"?{query}" if query else "")
        return page.missing("There is no such page here.", path)

    def send_saved(self, path: str) -> None:
        """A file from the library's files folder, or the part of it a video player asks for."""
        root = self.app.library.files
        file = root.joinpath(*[piece for piece in path[7:].split("/") if piece])
        kind = _TYPES.get(file.suffix.lower())
        if (kind is None or any(piece in ("..", ".") or "\\" in piece or ":" in piece for piece in path[7:].split("/"))
                or not file.is_file() or root not in file.resolve().parents):
            return self.answer(404, "Not in this library.", "text/plain; charset=utf-8")
        with open(file, "rb") as handle:
            info = os.fstat(handle.fileno())
            size, tag = info.st_size, f'"{info.st_mtime_ns:x}-{info.st_size:x}"'
            if self.headers.get("If-None-Match") == tag:
                return self.answer(304, b"", kind, cache="max-age=60", ETag=tag)
            start, end, status = 0, size - 1, 200
            wanted = re.fullmatch(r"bytes=(\d*)-(\d*)", self.headers.get("Range", ""))
            if wanted and any(wanted.groups()) and size:
                first, last = wanted.groups()
                start = int(first) if first else max(0, size - int(last))
                end = min(size - 1, int(last)) if first and last else size - 1
                if start > end:
                    return self.answer(416, b"", kind, Content_Range=f"bytes */{size}")
                status = 206
            self.send_response(status)
            self.common(kind, "max-age=60")
            for name, value in (("Content-Length", str(end - start + 1)), ("Accept-Ranges", "bytes"), ("ETag", tag)):
                self.send_header(name, value)
            if status == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            self.end_headers()
            if self.command == "HEAD":
                return
            handle.seek(start)
            left = end - start + 1
            while left > 0:
                chunk = handle.read(min(256 * 1024, left))
                if not chunk:
                    self.close_connection = True
                    break
                self.wfile.write(chunk)
                left -= len(chunk)

    # changing ---------------------------------------------------------------

    def do_POST(self) -> None:
        parts = urllib.parse.urlsplit(self.path)
        size = number(self.headers.get("Content-Length")) or 0
        origin = self.headers.get("Origin")
        own = {f"http://{name}:{self.server.server_port}" for name in ("127.0.0.1", "localhost")}
        try:
            if not self.local() or (origin is not None and origin not in own):
                self.close_connection = True
                return self.answer(403, "Not available from other addresses.", "text/plain; charset=utf-8")
            if parts.path == "/library/upload":
                return self.upload(dict(urllib.parse.parse_qsl(parts.query)), size)
            if size > 1024 * 1024:
                self.close_connection = True
                return self.answer(413, "Too much text.", "text/plain; charset=utf-8")
            form = urllib.parse.parse_qs(self.rfile.read(size).decode("utf-8", "replace"))
            if not secrets.compare_digest(form.get("token", [""])[0], self.app.token):
                return self.go("/library", "This page was from before the program was restarted. Please try again.")
            following = form.get("next", ["/library"])[0]
            try:
                text, following = self.change(parts.path, form, following)
            except Problem as exc:
                text = str(exc)
            except (OSError, sqlite3.Error) as exc:
                text = f"That did not work: {exc}"
            self.go(following, text)
        except (ConnectionError, TimeoutError):
            self.close_connection = True

    def change(self, path: str, form: dict, following: str) -> tuple[str, str]:
        app, library, worker = self.app, self.app.library, self.app.worker

        def field(name: str) -> str:
            return form.get(name, [""])[0]
        wants = None  # what was ticked, when there was something to tick
        if field("picked"):
            wants = ",".join(want for want in WANTS if want in form.get("want", []) or (want == "flipnotes" and path == "/archive/add")) or "-"
        if path == "/archive/add":
            found = things_in(" ".join(form.get("fsid", [])))
            if not found:
                raise Problem("There is no address in that. Paste the address of a profile, a channel, a category, a playlist, a Flipnote or the news on sudomemo.net, "
                              f"for example {ORIGIN}/user/0123456789ABCDEF@DSi.")
            if wants is not None:  # also for the + buttons from now on
                library.set_meta(wants=wants)
            for kind, target in found:
                library.enqueue(kind, target, wants=wants)
            worker.wake()
            if any(kind in ("channel", "section") for kind, _target in found):
                following = "/library"  # there it asks how much of a big channel is wanted
            what = self.name(found[0][1]) if found[0][0] == "creator" else "the news" if found[0] == ("news", "") else f"the {WHAT.get(found[0][0], found[0][0])}"
            return (f"Archiving {what}. You can keep browsing; the progress is under My library." if len(found) == 1
                    else f"{len(found)} things are archived one after another."), following
        if path == "/archive/start":
            kind, target, mode = field("kind"), field("target"), field("mode")
            pattern = {"creator": FSID, "lists": re.compile(f"(?:{FSID.pattern})?"), "channel": DIGITS, "playlist": DIGITS, "flipnote": FLIPNOTE,
                       "section": re.compile(r"\d{1,4}"), "news": re.compile(f"(?:{NEWS.pattern})?"),
                       "family": re.compile(r"(?:creator|channel|playlist|flipnote|lists|news|section):[\w-]{0,100}")}.get(kind)
            if pattern is None or not pattern.fullmatch(target) or mode not in ("", "part", "all", "full", "notes"):
                raise Problem("That button is not known. Please reload the page.")
            library.enqueue(kind, target, mode, wants=wants)
            worker.wake()
            return {"creator": f"Updating {self.name(target)}.", "flipnote": "Reading this Flipnote. That takes a few seconds; then reload the page."}.get(kind, ""), following
        if path == "/archive/update-all":
            with library.reading() as db:
                everyone = [row[0] for row in db.execute("SELECT fsid FROM creators ORDER BY archived_at")]
            for item in everyone:
                library.enqueue("creator", item, "full" if field("mode") == "full" else "", wants=wants)
            worker.wake()
            return f"Updating {plural(len(everyone), 'creator')}.", following
        if path == "/archive/comments" and FLIPNOTE.fullmatch(field("flipnote")):
            if field("wanted") != "yes":
                library.pause_comments(field("flipnote"))
                return "Paused. The comments that are saved stay, and Resume goes on from there.", following
            library.resume_comments(field("flipnote"))
            worker.wake()
            return "Reading the other comments. You can keep browsing.", following
        if path == "/archive/big-comments":
            shown = [flipnote for flipnote in form.get("shown", []) if FLIPNOTE.fullmatch(flipnote)]
            chosen = library.answer_comments(shown, set(form.get("flipnote", [])) if field("wanted") == "yes" else set())
            if chosen:
                library.enqueue("comments", "", turn=LAST)
                worker.wake()
                return f"{plural(chosen, 'comment list')} will be read when nothing else is waiting.", following
            return "They are left out. The page of each Flipnote has a button to resume its comments.", following
        if path == "/archive/remove":
            fsid, channel, busy = fsid_in(field("fsid")), field("channel"), {live["target"] for live in worker.running()}
            if (fsid or channel) in busy:
                raise Problem("This is being archived right now. Pause it first, under My library.")
            if fsid:
                name = self.name(fsid)
                library.remove_creator(fsid)
                return f"{name} was removed.", "/library"
            if DIGITS.fullmatch(channel):
                return f"{plural(library.remove_channel(channel), 'Flipnote')} removed.", "/library"
        if path == "/archive/stop":
            worker.stop()
            return "Everything is paused. What is saved so far is kept.", following
        if path == "/archive/line":
            step, job, beside = (field("do").split(":") + ["", ""])[:3]
            job = number(job) or 0
            if step == "pause":
                worker.pause(job)
            elif step == "resume" and job:
                worker.resume(job)
            elif step == "remove":
                worker.dismiss(job)
            elif step in ("first", "up", "down", "before", "after"):
                worker.move(job, step, number(beside) or 0)
            else:
                raise Problem("That button is not known. Please reload the page.")
            return "", following
        if path == "/archive/cancel":
            amount = worker.cancel()
            return f"Everything was cancelled ({plural(amount, 'job')}). Nothing more is read from Sudomemo, and what is saved stays.", "/library"
        if path == "/archive/resume":
            worker.resume()
            return "", following
        if path == "/archive/dismiss":
            worker.dismiss(number(field("job")) or 0)
            return "", following
        if path.startswith("/groups/"):
            return self.change_group(path[8:], form, following)
        if path == "/library/open":
            return app.add_path(field("path")), following
        if path == "/library/pick":
            return self.pick(field("kind")), following
        if path == "/library/export" and field("kind") == "some":
            things = self.chosen(form) + [("group", group) for group in form.get("pack", []) if GROUP.fullmatch(group)]
            if not things:
                raise Problem("Nothing was chosen.")
            what = self.called(things)
            library.enqueue("export", str(pack_name(library, what)), json.dumps(things))
            worker.wake()
            return f"Packing {what} with the program. When it is done, a button here shows the .zip.", "/library"
        if path == "/library/export":
            empty = field("kind") == "empty"
            name = f"{FOLDER_NAME} (empty)" if empty else f"{FOLDER_NAME} {datetime.now():%Y-%m-%d %H%M}"
            library.enqueue("export", str(library.folder / "exports" / f"{name}.zip"), "empty" if empty else "")
            worker.wake()
            return "Packing an empty copy of the program." if empty else "Packing the whole library.", following
        if path == "/library/show":
            with library.reading() as db:
                job = db.execute("SELECT target FROM queue WHERE id=? AND kind='export'", (number(field("job")),)).fetchone()
            show_folder(Path(job[0]) if job else library.folder)
            return "", following
        raise Problem("That button is not known. Please reload the page.")

    @staticmethod
    def chosen(form: dict) -> list[tuple[str, str]]:
        return list(dict.fromkeys((kind, target) for kind, rule in (("creator", FSID), ("flipnote", FLIPNOTE)) for target in form.get(kind, []) if rule.fullmatch(target)))

    def called(self, things: list[tuple[str, str]]) -> str:
        """What a person would call these."""
        if len(things) == 1:
            kind, target = things[0]
            if kind == "creator":
                return self.name(target)
            with self.app.library.reading() as db:
                row = db.execute("SELECT title FROM flipnotes WHERE id=?" if kind == "flipnote" else "SELECT name FROM collections WHERE id=?", (target,)).fetchone()
            return (row[0] if row else "") or target
        amounts = [(sum(1 for kind, _target in things if kind == of), text) for of, text in (("creator", "creator"), ("flipnote", "Flipnote"), ("group", "group"))]
        return " and ".join(plural(amount, text) for amount, text in amounts if amount)

    def change_group(self, action: str, form: dict, following: str) -> tuple[str, str]:
        library = self.app.library
        things = self.chosen(form)
        group, name = form.get("group", [""])[0], form.get("name", [""])[0]
        if action == "new":
            return "The group is ready. Now put something in it.", f"/groups/{library.make_group(name)}"
        if action == "change":
            library.change_group(group, name, form.get("note", [""])[0].replace("\r\n", "\n"))
            return "Saved.", following
        if action == "delete":
            return f"The group {library.delete_group(group)} was deleted. What was in it is still in your library.", "/groups"
        if not things:
            raise Problem("Nothing was chosen.")
        if action == "add":
            if group == "new":
                group = self.group_called(name)
            name, amount = library.into_group(group, things)
            already = len(things) - amount
            return f"{amount:,} added to {name}." + (f" {already:,} {'was' if already == 1 else 'were'} in it already." if already else ""), following
        if action == "take":
            name, amount = library.out_of_group(form.get("from", [""])[0], things)
            stay = len(things) - amount
            return f"{amount:,} taken out of {name}." + (f" {plural(stay, 'Flipnote')} {'stays' if stay == 1 else 'stay'}, because the whole creator is in the group." if stay else ""), following
        if action == "set":
            wanted, shown = ({item for item in form.get(field, []) if GROUP.fullmatch(item)} for field in ("group", "shown"))
            if name.strip():
                wanted.add(self.group_called(name))
            library.set_groups(*things[0], wanted, shown)
            return f"Saved. It is in {plural(len(wanted), 'group')} now." if wanted else "Saved. It is not in any group now.", following
        raise Problem("That button is not known. Please reload the page.")

    def group_called(self, name: str) -> str:
        """The group with this name; it is made when there is none."""
        with self.app.library.reading() as db:
            found = self.app.library.group_named(db, group_name(name))
        return found or self.app.library.make_group(name)

    def name(self, fsid: str) -> str:
        with self.app.library.reading() as db:
            row = db.execute("SELECT name FROM people WHERE fsid=?", (fsid,)).fetchone()
        return row[0] if row else fsid

    def pick(self, kind: str) -> str:
        start = next((place for place in usual_places() if place.is_dir()), Path.home())
        chosen = choose(kind if kind in ("folder", "zip", "s2r") else "folder", start)
        return self.app.add_path(chosen) if chosen else ""

    def upload(self, asked: dict, size: int) -> None:
        """A file dropped on a page: copied into the library's 'incoming' folder, then added. With the size in the
        address and no contents, only whether that would be possible."""
        library, name, asking = self.app.library, asked.get("name", ""), "size" in asked
        try:
            if not secrets.compare_digest(self.headers.get("X-Token", ""), self.app.token):
                raise Problem("This page is from before the program was restarted. Reload it and try again.")
            if not_usable(name):
                raise Problem(not_usable(name))
            needed = (number(asked["size"]) or 0) if asking else size
            if needed <= 0:
                raise Problem(f"{name} is empty.")
            if needed + 200 * 1024 * 1024 > shutil.disk_usage(library.folder).free:
                raise Problem("There is not enough free space on this disk to add that file.")
            if asking:
                return self.answer(200, "{}", "application/json")
            safe = re.sub(r"[^\w .@()-]", "_", Path(name).name).strip(". ")[-100:] or "file"
            destination = library.folder / "incoming" / secrets.token_hex(4) / safe
            destination.parent.mkdir(parents=True, exist_ok=True)
            left = size
            with open(destination, "wb") as handle:
                while left:
                    chunk = self.rfile.read(min(1024 * 1024, left))
                    if not chunk:
                        break
                    handle.write(chunk)
                    left -= len(chunk)
            try:
                if left:
                    raise Problem("The file did not arrive completely.")
                text = self.app.add_path(destination)
            except Problem:
                shutil.rmtree(destination.parent, ignore_errors=True)
                raise
            self.answer(200, json.dumps({"next": "/library?said=" + self.app.say(text)}), "application/json")
        except Problem as exc:
            self.close_connection = True
            self.answer(400, str(exc), "text/plain; charset=utf-8")


def show_folder(path: Path) -> None:
    """Open a folder in this computer's file manager, or the folder of a file with that file selected."""
    while not path.exists():  # moved or deleted since
        path = path.parent
    if os.name == "nt" and path.is_file():
        subprocess.Popen(f'explorer /select,"{path}"')
    elif os.name == "nt":
        os.startfile(path if path.is_dir() else path.parent)
    elif sys.platform == "darwin":
        subprocess.Popen(["open", *(["-R"] if path.is_file() else []), str(path)])
    else:
        subprocess.Popen(["xdg-open", str(path if path.is_dir() else path.parent)])


# ---------------------------------------------------------------- starting up

def default_library() -> Path:
    """The folder this copy is in; a copy of only this file makes one next to itself."""
    here = Path(__file__).resolve().parent
    return here.parent if here.name == "program" else here / FOLDER_NAME


def steady_window() -> None:
    """On Windows a click into the black window stops the program until a key is pressed. Switch that off."""
    if os.name == "nt":
        import ctypes
        kernel, mode = ctypes.WinDLL("kernel32"), ctypes.c_uint()
        kernel.GetStdHandle.restype = ctypes.c_void_p
        window = ctypes.c_void_p(kernel.GetStdHandle(-10))
        if kernel.GetConsoleMode(window, ctypes.byref(mode)):
            kernel.SetConsoleMode(window, (mode.value | 0x80) & ~0x40)


def running_copy(library: Library) -> int:
    """The port of another copy that has this library open, or 0."""
    try:
        port = int(json.loads((library.folder / "running.json").read_text(encoding="utf-8"))["port"])
        connection = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
        connection.request("GET", "/api/ping")
        answer = json.loads(connection.getresponse().read())
        return port if answer == {"app": AGENT, "library": library.meta("library_id")} else 0
    except (OSError, ValueError, KeyError, TypeError, http.client.HTTPException):
        return 0


def serve(library: Library, port: int, browser: bool) -> int:
    worker = Worker(library)
    app = App(library, worker)
    handler = type("LibraryHandler", (Handler,), {"app": app})
    server = None
    for candidate in dict.fromkeys((port, 0)):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", candidate), handler)
            break
        except OSError:
            continue
    if server is None:
        raise Problem("No free port was found for the pages.")
    server.daemon_threads = True
    address = f"http://127.0.0.1:{server.server_port}/"
    write_text(library.folder / "running.json", json.dumps({"port": server.server_port}))
    worker.start()
    print(f"\n  Offline Sudomemo is open in your web browser. If you do not see it, type this address there:\n\n      {address}\n\n"
          "  Keep this window open while you use it. When you are done, close this window.\n")
    if browser:
        begin = library.meta("opens") or ""  # a copy with one creator, Flipnote or group begins there
        begin = begin[1:] if re.fullmatch(r"/(user|watch|groups)/\w+(@DSi)?", begin, re.ASCII) else ""
        threading.Timer(0.5, webbrowser.open, (address + begin,)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n[i] Closing.")
    finally:
        worker.close()
        server.server_close()
        remove_quietly(library.folder / "running.json")
    return 0


def jobs_for(command: str, items: list[str], everything: bool = False) -> list[tuple[str, str, str]]:
    """The jobs a command line asks for: (kind, target, mode)."""
    if command in ("open", "cancel") or (command == "update" and not items):
        return []
    if not items:
        raise Problem({"add": "Say what to add: the address of a profile, channel, category, playlist, Flipnote or the news.", "merge": "Say which library folder or .zip to merge.",
                       "ppm": "Say which file to add: a .zip or folder of .ppm files, or a .S2R file.", "export": "Say where to save the .zip."}[command])
    if command in ("add", "update"):
        expanded = []
        for item in items:
            candidate = Path(item).expanduser()
            if command == "add" and candidate.suffix.lower() in (".html", ".htm", ".txt") and candidate.is_file():
                expanded += things_in_file(candidate)
            elif things_in(item):
                expanded += things_in(item)
            else:
                raise Problem(f"{item} is not an address on Sudomemo or an FSID.")
        if not everything and any(kind == "section" for kind, _target in expanded):
            raise Problem("A category is a lot: all its channels, which can take days. Add --all if that is what you want.")
        modes = {"channel": "all" if everything else "part", "section": "all", "news": "notes" if everything else ""}
        return [(kind, target, modes.get(kind, "")) for kind, target in dict.fromkeys(expanded)]
    if command == "export":
        things = [thing for item in items if not item.lower().endswith(".zip") for thing in things_in(item)]
        if things:
            places = [item for item in items if item.lower().endswith(".zip")]
            if len(places) != 1 or any(kind not in ("creator", "flipnote") for kind, _target in things):
                raise Problem("To pack only a part, say one name ending in .zip and the addresses of creators or Flipnotes.")
            return [("export", str(Path(places[0]).expanduser().resolve()), json.dumps(list(dict.fromkeys(things))))]
    paths = [Path(item).expanduser().resolve() for item in items]
    for path in paths:
        if command != "export" and not path.exists():
            raise Problem(f"There is nothing at {path}.")
    return [({"ppm": "s2r"}.get(command, command), str(path), "") for path in paths]


def run(arguments: list[str]) -> int:
    parser = argparse.ArgumentParser(prog="offline_sudomemo.py", formatter_class=argparse.RawDescriptionHelpFormatter, description=__doc__)
    parser.add_argument("command", nargs="?", choices=["open", "add", "update", "merge", "ppm", "export", "cancel"], default="open", help=argparse.SUPPRESS)
    parser.add_argument("items", nargs="*", help=argparse.SUPPRESS)
    parser.add_argument("--library", metavar="FOLDER", help="where the library is kept")
    parser.add_argument("--port", type=int, default=8768, help="port of the local website")
    parser.add_argument("--no-browser", action="store_true", help="do not open the browser")
    parser.add_argument("--all", action="store_true", help=f"with add: whole channels, not only {PART} Flipnotes; also the Flipnotes shown in the news")
    parser.add_argument("--genealogies", action="store_true", help="with add or update: also the originals and all spin-offs")
    parser.add_argument("--no-comments", action="store_true", help="with add or update: without comments")
    parser.add_argument("--no-lists", action="store_true", help="with add or update: without playlists and shelves")
    options = parser.parse_args(arguments)
    wants = None
    if options.genealogies or options.no_comments or options.no_lists:
        left_out = {"comments": options.no_comments, "lists": options.no_lists, "tree": not options.genealogies}
        wants = ",".join(want for want in WANTS if not left_out.get(want))
    wanted = jobs_for(options.command, options.items, options.all)
    library = Library(Path(options.library) if options.library else default_library())
    if options.command == "update" and not wanted:
        with library.reading() as db:
            wanted = [("creator", row[0], "") for row in db.execute("SELECT fsid FROM creators ORDER BY archived_at")]
        if not wanted:
            raise Problem("There is nobody in this library yet.")
    lock = lock_library(library)
    if lock is None:  # another copy has it open: let that one do the work
        for kind, target, mode in wanted:
            library.enqueue(kind, target, mode, wants=wants)
        port = running_copy(library)
        if not port:
            raise Problem("Another copy of this program is using this library. Close it first.")
        if options.command == "cancel":
            print("[i] This library is open. Press “Cancel everything” there, or close its window: that stops it too.")
            wanted = [("cancel", "", "")]
        print(f"[i] This library is already open at http://127.0.0.1:{port}/" + (" and will do that now." if wanted and options.command != "cancel" else ""))
        if not options.no_browser:
            webbrowser.open(f"http://127.0.0.1:{port}/" + ("library" if wanted else ""))
        return 0
    try:
        Log.begin(library.folder)
        bundle(library)
        if options.command == "open":
            steady_window()
            threading.Thread(target=fetch_parts, args=(library,), daemon=True).start()
            return serve(library, options.port, not options.no_browser)
        worker, results = Worker(library, chatty=True), []
        if options.command == "cancel":
            print(f"[+] Cancelled {plural(worker.cancel(), 'job')}. Nothing more is read from Sudomemo, and what is saved stays.")
            return 0
        for kind, target, mode in wanted:
            library.enqueue(kind, target, mode, wants=wants)
        while "paused" not in results:
            job = library.next_job()  # also what these bring with them, like the rest of a long comment list
            if job is None:
                break
            print(f"[>] {job['kind']} {job['target']}".rstrip())
            results.append(worker.process(job))
        for job in library.jobs("kind='comments' AND state='asking'"):
            print(f"[i] {plural(len(loads(job['data'], [])), 'Flipnote')} with a very long comment list: the rest is read the next time you open the library, unless you say no there.")
        for job in library.jobs("kind='family' AND state='asking'"):
            print("[i] There are many more Flipnotes in the genealogies: open the library to choose how many are saved.")
        results = [state for state in results if state != "waiting"]  # those were parts of a longer job
        if options.command in ("add", "update"):
            with library.reading() as db:
                bare = db.execute("SELECT COUNT(*) FROM flipnotes WHERE COALESCE(ppm, 0)=0").fetchone()[0]
            if bare:
                print(f"[i] {plural(bare, 'Flipnote')} without the original .ppm file. For your own Flipnotes:")
                for step, text in enumerate(PPM_STEPS, 1):
                    print(f"    {step}. {plain_text(text)}")
                print("    Then run:  offline_sudomemo.py ppm <file.S2R>")
        return 0 if set(results) == {"done"} else 1
    finally:
        lock.close()


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):  # Windows consoles cannot show every letter people use in names
        sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)
    try:
        return run(sys.argv[1:])
    except KeyboardInterrupt:
        print("\n[i] Stopped. Everything saved so far is kept.")
        return 130
    except Problem as exc:
        print(f"[!] {exc}")
    except (OSError, sqlite3.Error) as exc:
        print(f"[!] {type(exc).__name__}: {exc}")
        if isinstance(exc, PermissionError) or "unable to open" in str(exc) or "readonly" in str(exc):
            print("    This folder cannot be changed. Move the whole folder somewhere else, for example to your Documents, and start it there.")
    # The start files keep the message on screen themselves.
    if len(sys.argv) == 1 and sys.stdin and sys.stdin.isatty() and not os.environ.get("OFFLINE_SUDOMEMO_STARTER"):
        input("Press Enter to close.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
