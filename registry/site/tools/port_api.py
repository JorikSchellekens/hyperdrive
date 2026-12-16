#!/usr/bin/env python3
"""Stateless HTTP API for hyperdrive's in-browser Ethereum-to-Starknet porter (/port/).

Fetches verified Solidity sources from Sourcify v2, runs `hyperdrive check --json`
and `hyperdrive build`, caches compiled Sierra/CASM artifacts on disk (LRU-bounded),
and serves them to the browser so the user's Starknet wallet can declare and deploy
directly.

Standard library only. Designed to sit behind Caddy on 127.0.0.1:8787 (/api/*).

Environment variables:
  HD_PORT_BIND       bind host (default: 127.0.0.1)
  HD_PORT_PORT       bind port (default: 8787)
  HD_PORT_BIN        path to hyperdrive binary (default: ~/.hyperdrive/bin/hyperdrive or PATH)
  HD_PORT_DATA       work/cache directory (default: /var/lib/hyperdrive-port)
  HD_PORT_MAX_CACHE  max cached builds kept on disk (default: 40)
"""

import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

SOURCIFY = "https://sourcify.dev/server"
FIELDS = "stdJsonInput,compilation,abi,proxyResolution"
ADDR_RE = re.compile(r"0x[0-9a-fA-F]{40}")
CODE_RE = re.compile(r"^HD\d{4}$")
KEY_RE = re.compile(r"^[0-9a-f]{16}$")
ART_RE = re.compile(r"^[A-Za-z0-9_$-]+\.(contract_class|compiled_contract_class)\.json$")

CHAIN_HINTS = [
    ("sepolia.etherscan.io", 11155111),
    ("holesky.etherscan.io", 17000),
    ("basescan.org", 8453),
    ("arbiscan.io", 42161),
    ("optimistic.etherscan.io", 10),
    ("polygonscan.com", 137),
]

BIND = os.environ.get("HD_PORT_BIND", "127.0.0.1")
PORT = int(os.environ.get("HD_PORT_PORT", "8787"))
DATA = Path(os.environ.get("HD_PORT_DATA", "/var/lib/hyperdrive-port"))
MAX_CACHE = int(os.environ.get("HD_PORT_MAX_CACHE", "40"))


def find_hyperdrive():
    env = os.environ.get("HD_PORT_BIN")
    if env:
        return env
    home_bin = Path.home() / ".hyperdrive" / "bin" / "hyperdrive"
    if home_bin.exists():
        return str(home_bin)
    found = shutil.which("hyperdrive")
    return found or "hyperdrive"


HD_BIN = find_hyperdrive()
BUILD_LOCK = threading.Lock()
QUEUE_LOCK = threading.Lock()
QUEUED_BUILDS = 0
MAX_QUEUE = 4
RATE_LOCK = threading.Lock()
RATE_HITS = collections.defaultdict(list)


def rate_ok(ip, bucket, limit, window_s=60):
    now = time.monotonic()
    key = (ip, bucket)
    with RATE_LOCK:
        hits = [t for t in RATE_HITS[key] if now - t < window_s]
        if len(hits) >= limit:
            RATE_HITS[key] = hits
            return False
        hits.append(now)
        RATE_HITS[key] = hits
        return True


def hd_version():
    try:
        r = subprocess.run([HD_BIN, "--version"], capture_output=True, text=True, timeout=5)
        return r.stdout.strip() if r.returncode == 0 else "unknown"
    except Exception:
        return "unknown"


def parse_input(raw, default_chain=1):
    s = (raw or "").strip()
    m = ADDR_RE.search(s)
    if not m:
        raise ValueError("Enter an Ethereum address (0x...) or an Etherscan contract URL.")
    addr = m.group(0).lower()
    chain = int(default_chain or 1)
    low = s.lower()
    for host, cid in CHAIN_HINTS:
        if host in low:
            chain = cid
            break
    # Also accept repo.sourcify.dev/<chain>/<addr>
    sm = re.search(r"sourcify\.dev/(\d+)/0x[0-9a-f]{40}", low)
    if sm:
        chain = int(sm.group(1))
    return chain, addr


def fetch_sourcify(chain_id, address):
    url = f"{SOURCIFY}/v2/contract/{chain_id}/{address}?fields={FIELDS}"
    req = urllib.request.Request(url, headers={"User-Agent": "hyperdrive-port/0.1"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise LookupError(f"Contract {address} on chain {chain_id} is not verified on Sourcify.")
        raise RuntimeError(f"Sourcify returned HTTP {exc.code}.")
    except Exception as exc:
        raise RuntimeError(f"Could not reach Sourcify: {exc}")

    comp = data.get("compilation") or {}
    std = data.get("stdJsonInput") or {}
    sources_raw = std.get("sources") or {}
    if not sources_raw:
        raise LookupError("Sourcify has no Solidity sources for this contract.")

    solc_long = comp.get("compilerVersion") or ""
    solc = solc_long.split("+")[0].lstrip("v")
    fqn = comp.get("fullyQualifiedName") or ""
    if ":" in fqn:
        target_path, target_name = fqn.rsplit(":", 1)
    else:
        target_name = comp.get("name") or ""
        target_path = next(iter(sources_raw.keys()))

    sources = {}
    for unit, body in sources_raw.items():
        if isinstance(body, dict) and "content" in body:
            sources[unit] = body["content"]
        elif isinstance(body, str):
            sources[unit] = body

    settings = std.get("settings") or {}
    remappings = settings.get("remappings") or []
    proxy = data.get("proxyResolution") or {}
    impls = [x.get("address") for x in (proxy.get("implementations") or []) if isinstance(x, dict) and x.get("address")]
    m_raw = data.get("match") or data.get("runtimeMatch") or ""
    matched = "full" if "exact" in m_raw or m_raw == "full" else "partial"

    return {
        "chain_id": chain_id,
        "address": data.get("address") or address,
        "name": target_name,
        "target_path": target_path,
        "solc": solc,
        "solc_long": solc_long,
        "match": matched,
        "source_url": f"https://repo.sourcify.dev/{chain_id}/{data.get('address') or address}",
        "is_proxy": bool(proxy.get("isProxy")),
        "implementations": impls,
        "abi": data.get("abi") or [],
        "remappings": remappings,
        "evm_version": settings.get("evmVersion"),
        "sources": sources,
    }


def safe_rel(unit):
    parts = [p for p in Path(unit).parts if p not in ("", ".", "..", "/")]
    if not parts:
        raise ValueError(f"invalid source path: {unit}")
    return Path(*parts)


def layout_project(v, acknowledge=None, links=None):
    proj = DATA / "work" / f"{v['chain_id']}-{v['address'].lower()}"
    src_root = proj / "src"
    if not (proj / ".ready").exists():
        if proj.exists():
            shutil.rmtree(proj)
        proj.mkdir(parents=True, exist_ok=True)
        for unit, content in v["sources"].items():
            dest = proj / safe_rel(unit)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")
        if v["remappings"]:
            (proj / "remappings.txt").write_text("\n".join(v["remappings"]) + "\n", encoding="utf-8")
        if v.get("evm_version"):
            (proj / "foundry.toml").write_text(f'[profile.default]\nevm_version = "{v["evm_version"]}"\n', encoding="utf-8")
        (proj / "meta.json").write_text(json.dumps({k: val for k, val in v.items() if k != "sources"}), encoding="utf-8")
        (proj / ".ready").write_text("ok")

    toml_lines = []
    if acknowledge:
        toml_lines.append("\n[acknowledge]")
        for code in sorted(set(acknowledge)):
            if CODE_RE.match(code):
                toml_lines.append(f'{code} = "acknowledged via hyperdrive web porter"')
    if links:
        toml_lines.append("\n[links]")
        for i, (evm_addr, sn_addr) in enumerate(sorted(links.items())):
            if ADDR_RE.fullmatch(evm_addr) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", sn_addr):
                toml_lines.append(f'link_{i} = {{ evm = "{evm_addr}", native = "{sn_addr}" }}')
    (proj / "hyperdrive.toml").write_text("\n".join(toml_lines) + "\n", encoding="utf-8")
    return proj


def run_check(proj, v):
    target = str(safe_rel(v["target_path"]))
    base_cmd = [HD_BIN, "check", target, "--contract", v["name"], "--json"]
    used_solc = v["solc"]
    cmd = base_cmd + (["--solc", used_solc] if used_solc else [])
    r = subprocess.run(cmd, cwd=proj, capture_output=True, text=True, timeout=45)
    out = r.stdout.strip()
    if not out.startswith("{") and used_solc:
        # Fallback to hyperdrive's pinned solc when older 0.8.x lacks IR codegen.
        r2 = subprocess.run(base_cmd, cwd=proj, capture_output=True, text=True, timeout=45)
        if r2.stdout.strip().startswith("{"):
            r = r2
            out = r2.stdout.strip()
            used_solc = "default"
    if not out.startswith("{"):
        err = (r.stderr or r.stdout or "hyperdrive check failed").strip()
        raise RuntimeError(err[:1000])
    report = json.loads(out)
    findings = report.get("findings") or []
    tiers = {
        "exact": report.get("exact_ops") or 0,
        "mapped": sum(1 for f in findings if f.get("tier") == "mapped"),
        "divergent": sum(1 for f in findings if f.get("tier") == "divergent"),
        "blocked": sum(1 for f in findings if f.get("tier") == "blocked"),
    }
    ctor = next((item for item in (v.get("abi") or []) if item.get("type") == "constructor"), None)
    return {
        "address": v["address"],
        "chain_id": v["chain_id"],
        "name": v["name"],
        "target_path": v["target_path"],
        "solc": used_solc,
        "deployed_solc": v["solc"],
        "sourcify_match": v["match"],
        "source_url": v["source_url"],
        "is_proxy": v["is_proxy"],
        "implementations": v["implementations"],
        "abi": v["abi"],
        "constructor": (ctor or {}).get("inputs") or [],
        "tiers": tiers,
        "findings": findings,
    }


def prune_cache():
    cache_root = DATA / "cache"
    if not cache_root.exists():
        return
    entries = sorted(
        [p for p in cache_root.iterdir() if p.is_dir()],
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    for old in entries[MAX_CACHE:]:
        shutil.rmtree(old, ignore_errors=True)


def run_build(chain_id, address, acknowledge, links):
    ack = sorted({c for c in (acknowledge or []) if CODE_RE.match(str(c))})
    lnk = {k.lower(): v for k, v in (links or {}).items() if ADDR_RE.fullmatch(str(k)) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", str(v))}
    key_raw = json.dumps({"chain_id": chain_id, "address": address.lower(), "ack": ack, "links": lnk}, sort_keys=True)
    cache_key = hashlib.sha256(key_raw.encode()).hexdigest()[:16]
    cache_dir = DATA / "cache" / cache_key
    manifest_path = cache_dir / "manifest.json"
    if manifest_path.exists():
        manifest_path.touch()
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        data["cached"] = True
        return data

    global QUEUED_BUILDS
    with QUEUE_LOCK:
        if QUEUED_BUILDS >= MAX_QUEUE:
            raise OverflowError("Compile queue is busy. Try again in a minute.")
        QUEUED_BUILDS += 1

    try:
        with BUILD_LOCK:
            if manifest_path.exists():
                data = json.loads(manifest_path.read_text(encoding="utf-8"))
                data["cached"] = True
                return data

            v = fetch_sourcify(chain_id, address)
            proj = layout_project(v, acknowledge=ack, links=lnk)
            target = str(safe_rel(v["target_path"]))
            cmd = [HD_BIN, "build", target, "--contract", v["name"]]
            if v["solc"]:
                cmd += ["--solc", v["solc"]]
            t0 = time.monotonic()
            r = subprocess.run(cmd, cwd=proj, capture_output=True, text=True, timeout=240)
            if r.returncode != 0 and v["solc"]:
                # Retry with default pinned solc if deployed solc failed in IR pipeline.
                cmd2 = [HD_BIN, "build", target, "--contract", v["name"]]
                r2 = subprocess.run(cmd2, cwd=proj, capture_output=True, text=True, timeout=240)
                if r2.returncode == 0:
                    r = r2
            elapsed = round(time.monotonic() - t0, 1)
            if r.returncode != 0:
                err = (r.stderr or r.stdout or "hyperdrive build failed").strip()
                raise RuntimeError(err[-1500:])

            out_dir = proj / "out" / v["name"]
            if not out_dir.exists():
                raise RuntimeError(f"build output directory missing: out/{v['name']}")

            # Determine class order: parts / libs first, main class last.
            sierra_files = sorted(out_dir.glob("*.contract_class.json"))
            main_name = v["name"]
            ordered = []
            for sf in sierra_files:
                cname = sf.name.removesuffix(".contract_class.json")
                if cname in ("HdRegistry", "HdAbi", "HdPrecompiles", "HdPrecompilesBls", "HdClone", "HdTloadProbe"):
                    continue
                if cname != main_name:
                    ordered.append(cname)
            if (out_dir / f"{main_name}.contract_class.json").exists():
                ordered.append(main_name)
            if not ordered:
                raise RuntimeError("No contract classes produced by hyperdrive build.")

            cache_dir.mkdir(parents=True, exist_ok=True)
            classes = []
            for cname in ordered:
                sf = out_dir / f"{cname}.contract_class.json"
                cf = out_dir / f"{cname}.compiled_contract_class.json"
                if not cf.exists():
                    continue
                shutil.copy2(sf, cache_dir / sf.name)
                shutil.copy2(cf, cache_dir / cf.name)
                casm_obj = json.loads(cf.read_text(encoding="utf-8"))
                casm_felts = len(casm_obj.get("bytecode") or [])
                classes.append({
                    "name": cname,
                    "is_main": cname == main_name,
                    "casm_felts": casm_felts,
                    "sierra_url": f"/api/artifact/{cache_key}/{sf.name}",
                    "casm_url": f"/api/artifact/{cache_key}/{cf.name}",
                })

            assumptions = ""
            ap = out_dir / "ASSUMPTIONS.md"
            if ap.exists():
                assumptions = ap.read_text(encoding="utf-8")

            ctor = next((item for item in (v.get("abi") or []) if item.get("type") == "constructor"), None)
            manifest = {
                "cache_key": cache_key,
                "cached": False,
                "address": v["address"],
                "chain_id": chain_id,
                "name": main_name,
                "solc": v["solc"],
                "sourcify_match": v["match"],
                "source_url": v["source_url"],
                "build_seconds": elapsed,
                "classes": classes,
                "abi": v["abi"],
                "constructor": (ctor or {}).get("inputs") or [],
                "assumptions_md": assumptions,
                "verify_cmd": f"hyperdrive verify {v['address']} --starknet <deployed-address> --network sepolia",
            }
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
            prune_cache()
            return manifest
    finally:
        with QUEUE_LOCK:
            QUEUED_BUILDS -= 1


class Handler(BaseHTTPRequestHandler):
    server_version = "hyperdrive-port/0.1"

    def log_message(self, fmt, *args):
        sys.stderr.write(f"[port-api] {self.client_address[0]} {fmt % args}\n")

    def client_ip(self):
        fwd = self.headers.get("X-Forwarded-For")
        return fwd.split(",")[0].strip() if fwd else self.client_address[0]

    def send_json(self, code, obj):
        body = json.dumps(obj, separators=(",", ":")).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def read_json(self):
        length = int(self.headers.get("Content-Length") or "0")
        if length <= 0 or length > 65536:
            raise ValueError("Invalid request body size.")
        return json.loads(self.rfile.read(length).decode("utf-8"))

    def do_GET(self):
        path = self.path.split("?", 1)[0]
        if path == "/api/health":
            self.send_json(200, {
                "ok": True,
                "version": hd_version(),
                "busy": BUILD_LOCK.locked(),
                "queue": QUEUED_BUILDS,
            })
            return
        if path.startswith("/api/artifact/"):
            parts = path.removeprefix("/api/artifact/").split("/")
            if len(parts) != 2 or not KEY_RE.match(parts[0]) or not ART_RE.match(parts[1]):
                self.send_json(400, {"error": "Invalid artifact path."})
                return
            fp = DATA / "cache" / parts[0] / parts[1]
            if not fp.exists():
                self.send_json(404, {"error": "Artifact expired or not found. Rebuild to regenerate it."})
                return
            raw = fp.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.end_headers()
            self.wfile.write(raw)
            return
        self.send_json(404, {"error": "Not found."})

    def do_POST(self):
        path = self.path.split("?", 1)[0]
        ip = self.client_ip()
        try:
            body = self.read_json()
        except Exception as exc:
            self.send_json(400, {"error": str(exc)})
            return

        if path == "/api/check":
            if not rate_ok(ip, "check", 20, 60):
                self.send_json(429, {"error": "Too many check requests. Wait a minute and try again."})
                return
            try:
                chain_id, addr = parse_input(body.get("input") or body.get("address"), body.get("chain_id", 1))
                v = fetch_sourcify(chain_id, addr)
                proj = layout_project(v)
                res = run_check(proj, v)
                self.send_json(200, res)
            except LookupError as exc:
                self.send_json(404, {"error": str(exc)})
            except ValueError as exc:
                self.send_json(400, {"error": str(exc)})
            except subprocess.TimeoutExpired:
                self.send_json(504, {"error": "hyperdrive check timed out."})
            except Exception as exc:
                self.send_json(500, {"error": str(exc)})
            return

        if path == "/api/build":
            if not rate_ok(ip, "build", 4, 60):
                self.send_json(429, {"error": "Too many build requests. Wait a minute and try again."})
                return
            try:
                chain_id, addr = parse_input(body.get("address") or body.get("input"), body.get("chain_id", 1))
                res = run_build(chain_id, addr, body.get("acknowledge"), body.get("links"))
                self.send_json(200, res)
            except OverflowError as exc:
                self.send_json(429, {"error": str(exc)})
            except LookupError as exc:
                self.send_json(404, {"error": str(exc)})
            except ValueError as exc:
                self.send_json(400, {"error": str(exc)})
            except subprocess.TimeoutExpired:
                self.send_json(504, {"error": "Build timed out (240s limit). Try building locally with the hyperdrive CLI."})
            except Exception as exc:
                self.send_json(500, {"error": str(exc)})
            return

        self.send_json(404, {"error": "Not found."})


def main():
    DATA.mkdir(parents=True, exist_ok=True)
    srv = ThreadingHTTPServer((BIND, PORT), Handler)
    sys.stderr.write(f"[port-api] listening on http://{BIND}:{PORT} (bin={HD_BIN}, data={DATA})\n")
    srv.serve_forever()


if __name__ == "__main__":
    main()
