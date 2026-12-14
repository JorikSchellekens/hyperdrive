"""Generate 1200x630 PNG Open Graph social preview cards via rsvg-convert.

Cards match static/og.svg's palette and mark, are cached by SVG content hash
in .og-cache/ so repeated builds are instant, and fall back to /og.png when
rsvg-convert is unavailable.
"""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import html
import os
from pathlib import Path
import shutil
import subprocess
import textwrap


def rsvg_bin():
    return shutil.which("rsvg-convert") or (
        "/opt/homebrew/bin/rsvg-convert" if os.access("/opt/homebrew/bin/rsvg-convert", os.X_OK) else None
    )


def _clean(text):
    return " ".join((text or "").replace("\u2014", " - ").replace("\u2013", "-").split())


def _wrap(text, width, max_lines):
    text = _clean(text)
    if not text:
        return []
    lines = textwrap.wrap(text, width=width, break_long_words=False, break_on_hyphens=False)
    if len(lines) <= max_lines:
        return lines
    kept = lines[:max_lines]
    last = kept[-1]
    if len(last) > width - 3:
        last = last[: max(1, width - 3)].rstrip(" ,;:-")
    kept[-1] = last.rstrip(".") + "..."
    return kept


def render_svg(kicker, title, subtitle, badge_text="", footer="Ethereum Solidity -> Native Starknet", host="hyperdrive.mempoolsurfer.com"):
    kicker = _clean(kicker).upper()
    title = _clean(title)
    subtitle = _clean(subtitle)
    badge_text = _clean(badge_text)
    footer = _clean(footer)
    host = _clean(host)

    max_word = max((len(w) for w in title.split()), default=0)
    if max_word > 24 or len(title) > 44:
        title_size, wrap_w, line_h = 44, 34, 54
    elif max_word > 18 or len(title) > 26:
        title_size, wrap_w, line_h = 54, 28, 64
    else:
        title_size, wrap_w, line_h = 62, 24, 72

    title_lines = _wrap(title, wrap_w, 2)
    sub_lines = _wrap(subtitle, 60, 2)

    badge_svg = ""
    if badge_text:
        bw = max(120, int(len(badge_text) * 10.6 + 40))
        bx = 1112 - bw
        badge_svg = (
            f'<rect x="{bx}" y="78" width="{bw}" height="40" rx="20" '
            f'fill="#FFB49A" fill-opacity="0.14" stroke="#FFB49A" stroke-opacity="0.45" stroke-width="1.5"/>'
            f'<text x="{bx + bw / 2:.1f}" y="104" text-anchor="middle" '
            f'font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="18" font-weight="600" '
            f'fill="#FFD2C2" letter-spacing="0.3">{html.escape(badge_text)}</text>'
        )

    y_title = 286 if len(title_lines) > 1 else 306
    title_svg = "".join(
        f'<text x="88" y="{y_title + i * line_h}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" '
        f'font-size="{title_size}" font-weight="700" fill="#FFFFFF" letter-spacing="-1.2">{html.escape(line)}</text>'
        for i, line in enumerate(title_lines)
    )

    y_sub = y_title + (len(title_lines) - 1) * line_h + 56
    sub_svg = "".join(
        f'<text x="88" y="{y_sub + i * 38}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" '
        f'font-size="27" font-weight="400" fill="#C9C7F5">{html.escape(line)}</text>'
        for i, line in enumerate(sub_lines)
    )

    kicker_svg = (
        f'<text x="88" y="{y_title - 64}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" '
        f'font-size="22" font-weight="700" fill="#FFB49A" letter-spacing="1.6">{html.escape(kicker)}</text>'
    ) if kicker else ""

    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 630" width="1200" height="630">
<defs>
<radialGradient id="page" cx="0.38" cy="0.42" r="0.88"><stop offset="0" stop-color="#2E2A9E"/><stop offset="0.55" stop-color="#16136A"/><stop offset="1" stop-color="#090838"/></radialGradient>
<linearGradient id="bg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#25228C"/><stop offset="0.55" stop-color="#12105E"/><stop offset="1" stop-color="#08083A"/></linearGradient>
<radialGradient id="glow" cx="0.5703125" cy="0.5" r="0.42"><stop offset="0" stop-color="#FF8A6B" stop-opacity="0.55"/><stop offset="0.45" stop-color="#EC796B" stop-opacity="0.18"/><stop offset="1" stop-color="#EC796B" stop-opacity="0"/></radialGradient>
<radialGradient id="accent" cx="0.88" cy="0.22" r="0.42"><stop offset="0" stop-color="#FFB49A" stop-opacity="0.16"/><stop offset="1" stop-color="#FFB49A" stop-opacity="0"/></radialGradient>
<linearGradient id="st" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#FFFFFF"/><stop offset="0.6" stop-color="#FFE6DC"/><stop offset="1" stop-color="#FFB49A"/></linearGradient>
<linearGradient id="bar" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="#EC796B" stop-opacity="0"/><stop offset="0.55" stop-color="#F59A82" stop-opacity="0.85"/><stop offset="1" stop-color="#FFFFFF"/></linearGradient>
<linearGradient id="rim" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#FFFFFF" stop-opacity="0.22"/><stop offset="0.5" stop-color="#FFFFFF" stop-opacity="0"/></linearGradient>
</defs>
<rect width="1200" height="630" fill="url(#page)"/>
<rect width="1200" height="630" fill="url(#accent)"/>
<g transform="translate(86 58) scale(0.30)">
<rect x="8" y="8" width="240" height="240" rx="58" fill="url(#bg)"/>
<rect x="8" y="8" width="240" height="240" rx="58" fill="url(#glow)"/>
<rect x="8.75" y="8.75" width="238.5" height="238.5" rx="57.3" fill="none" stroke="url(#rim)" stroke-width="1.5"/>
<rect x="59.0" y="94.5" width="54" height="7" rx="3.5" fill="url(#bar)"/>
<rect x="42.0" y="124.0" width="92" height="8" rx="4.0" fill="url(#bar)"/>
<rect x="59.0" y="154.5" width="54" height="7" rx="3.5" fill="url(#bar)"/>
<path d="M146,68 C152.72,108.8 165.2,121.28 206,128 C165.2,134.72 152.72,147.2 146,188 C139.28,147.2 126.8,134.72 86,128 C126.8,121.28 139.28,108.8 146,68 Z" fill="url(#st)"/>
</g>
<text x="176" y="109" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="34" font-weight="700" fill="#FFFFFF" letter-spacing="-0.6">hyperdrive</text>
{badge_svg}
{kicker_svg}
{title_svg}
{sub_svg}
<line x1="88" y1="534" x2="1112" y2="534" stroke="#FFFFFF" stroke-opacity="0.16" stroke-width="1.5"/>
<text x="88" y="576" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="22" font-weight="500" fill="#C9C7F5">{html.escape(footer)}</text>
<text x="1112" y="576" text-anchor="end" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="22" font-weight="500" fill="#9E9CE0">{html.escape(host)}</text>
</svg>
"""


class OGBuilder:
    def __init__(self, out_dir, cache_dir, fallback_png, host="hyperdrive.mempoolsurfer.com"):
        self.out_dir = Path(out_dir) / "og"
        self.cache_dir = Path(cache_dir)
        self.fallback_png = Path(fallback_png)
        self.host = host
        self.bin = rsvg_bin()
        self.queue = {}

    def add(self, key, kicker, title, subtitle, badge_text="", footer="Ethereum Solidity -> Native Starknet"):
        if not self.bin:
            return "/og.png"
        self.queue[key] = render_svg(kicker, title, subtitle, badge_text, footer, self.host)
        return f"/og/{key}.png"

    def flush(self):
        if not self.queue or not self.bin:
            return (0, 0, 0)
        self.out_dir.mkdir(parents=True, exist_ok=True)
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        hits = 0
        misses = []
        for key, svg in self.queue.items():
            h = hashlib.sha256(svg.encode("utf-8")).hexdigest()[:16]
            cached = self.cache_dir / f"{h}.png"
            dest = self.out_dir / f"{key}.png"
            if cached.exists():
                shutil.copy2(cached, dest)
                hits += 1
            else:
                misses.append((key, svg, cached, dest))

        def _render(item):
            key, svg, cached, dest = item
            try:
                res = subprocess.run(
                    [self.bin, "-w", "1200", "-h", "630"],
                    input=svg.encode("utf-8"),
                    capture_output=True,
                    check=True,
                )
                cached.write_bytes(res.stdout)
                dest.write_bytes(res.stdout)
                return True
            except (OSError, subprocess.CalledProcessError):
                if self.fallback_png.exists():
                    shutil.copy2(self.fallback_png, dest)
                return False

        rendered = 0
        if misses:
            workers = min(8, len(misses))
            with ThreadPoolExecutor(max_workers=workers) as pool:
                for ok in pool.map(_render, misses):
                    if ok:
                        rendered += 1
        return (len(self.queue), hits, rendered)
