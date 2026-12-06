# /// script
# requires-python = ">=3.11"
# dependencies = ["pillow==11.3.0"]
# ///
"""Fetch the project logos listed in registry/logos.toml for the site.

    uv run registry/site/tools/fetch_logos.py            # fetch, check sha256, write static/logos/
    uv run registry/site/tools/fetch_logos.py --update   # record the sha256 of what was fetched
    uv run registry/site/tools/fetch_logos.py --only uniswap,aave

Each source is downloaded into a new empty temporary directory and only
ever decoded as an image by Pillow (PNG, WebP, JPEG or ICO; nothing else is
accepted, SVG included). The image is padded to a square on transparency,
resized to 96 and 192 pixels and saved as WebP without metadata (no EXIF,
ICC or XMP) to registry/site/static/logos/<id>-<size>.webp.

A sha256 mismatch stops the run: the source changed and the new image has
to be looked at before `--update` records it.
"""

import argparse
import hashlib
import io
import re
import sys
import tempfile
import tomllib
import urllib.request
from pathlib import Path

from PIL import Image

HERE = Path(__file__).resolve().parent
SITE = HERE.parent
TOML = SITE.parent / "logos.toml"
OUT = SITE / "static" / "logos"
SIZES = (96, 192)
FORMATS = {"PNG", "WEBP", "JPEG", "ICO"}
MAX_BYTES = 2 * 1024 * 1024
UA = "hyperdrive-registry-logo-fetch/1"


def fetch(url, into):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "image/png,image/webp,image/jpeg,image/*;q=0.5"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = r.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("larger than 2 MiB")
    path = into / "download.bin"
    path.write_bytes(data)
    return data


def square(img):
    img = img.convert("RGBA")
    w, h = img.size
    n = max(w, h)
    if w == h:
        return img
    canvas = Image.new("RGBA", (n, n), (0, 0, 0, 0))
    canvas.paste(img, ((n - w) // 2, (n - h) // 2))
    return canvas


def process(data, logo_id):
    img = Image.open(io.BytesIO(data))
    if img.format not in FORMATS:
        raise ValueError(f"not an accepted image format: {img.format}")
    if img.format == "ICO":
        img.size = max(img.ico.sizes())
    img.load()
    img = square(img)
    for s in SIZES:
        out = img.resize((s, s), Image.LANCZOS) if img.size[0] != s else img.copy()
        # A fresh image carries no info dict: nothing but pixels is written.
        clean = Image.new("RGBA", out.size)
        clean.putdata(list(out.getdata()))
        clean.save(OUT / f"{logo_id}-{s}.webp", "WEBP", quality=90, method=6)
    return img.size


def set_hash(text, logo_id, digest):
    key = f'"{logo_id}"' if logo_id[0].isdigit() else re.escape(logo_id)
    pat = re.compile(r"(\[logo\." + key + r"\]\n(?:[^\[]*?\n)?sha256 = )\"[0-9a-f]*\"")
    new, n = pat.subn(lambda m: m.group(1) + f'"{digest}"', text, count=1)
    if n != 1:
        sys.exit(f"could not record the sha256 of {logo_id} in {TOML}")
    return new


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--update", action="store_true", help="record the sha256 of each download in logos.toml")
    ap.add_argument("--only", default="", help="comma-separated logo ids")
    args = ap.parse_args()
    conf = tomllib.loads(TOML.read_text())
    logos = conf["logo"]
    only = [x for x in args.only.split(",") if x]
    OUT.mkdir(parents=True, exist_ok=True)
    text = TOML.read_text()
    failed = []
    for logo_id, meta in logos.items():
        if only and logo_id not in only:
            continue
        with tempfile.TemporaryDirectory(prefix="hd-logo-") as tmp:
            try:
                data = fetch(meta["source"], Path(tmp))
            except Exception as ex:  # noqa: BLE001
                failed.append(logo_id)
                print(f"{logo_id}: download failed: {ex}")
                continue
            digest = hashlib.sha256(data).hexdigest()
            want = meta.get("sha256") or ""
            if want and want != digest and not args.update:
                failed.append(logo_id)
                print(f"{logo_id}: sha256 {digest} != recorded {want}; look at the new image, then --update")
                continue
            if not want and not args.update:
                failed.append(logo_id)
                print(f"{logo_id}: no sha256 recorded; run with --update after checking the image")
                continue
            try:
                size = process(data, logo_id)
            except Exception as ex:  # noqa: BLE001
                failed.append(logo_id)
                print(f"{logo_id}: not a usable image: {ex}")
                continue
            if args.update:
                text = set_hash(text, logo_id, digest)
            print(f"{logo_id}: {len(data)} bytes, {size[0]}x{size[1]}, sha256 {digest[:12]}")
    if args.update:
        TOML.write_text(text)
    if failed:
        sys.exit(f"{len(failed)} failed: {', '.join(failed)}")


if __name__ == "__main__":
    main()
