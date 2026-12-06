# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""M12a compile survey: how well hyperdrive compiles popular mainnet contracts.

    uv run scripts/survey/survey.py resolve            # re-check the surveyed contracts on Sourcify
    uv run scripts/survey/survey.py run                # fetch, check, build all; write results/
    uv run scripts/survey/survey.py run --only Permit2,PEPE --jobs 2
    uv run scripts/survey/survey.py smoke              # hyperdrive diff (Cairo vs revm) of each scenario
    uv run scripts/survey/survey.py report             # rewrite results/README.md from results/*.json

The list of contracts is the registry catalog (registry/catalog.toml): every
entry with a [contract.survey] table, in catalog order, named by its
survey.name. A contract's smoke calls are its registry scenario
(registry/scenarios/<slug>.scenario: the `deploy <args>` line gives the
constructor arguments, every other line is a call). To survey a new
contract, add it to the catalog (`hdreg add`) with a [contract.survey] table.

For every surveyed contract the runner
  1. fetches the verified sources and settings from Sourcify into cache/
     (gitignored),
  2. lays them out as a hyperdrive project in work/<name>/ (gitignored):
     each source at its source unit name, remappings.txt from the metadata,
     an empty hyperdrive.toml,
  3. runs `hyperdrive check --json` with the contract's own solc version and
     with hyperdrive's pinned default,
  4. writes a hyperdrive.toml that acknowledges every divergent finding and
     links every unlinked hard-coded address (HD0172) to a placeholder
     native address, checks again, and runs `hyperdrive build` unless a
     blocked finding remains,
  5. writes results/<name>.json and results/README.md.

The hyperdrive binary defaults to target/release/hyperdrive of this checkout
(`cargo build --release -p hyperdrive`); override with --hyperdrive.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures as cf
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
import tomllib
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
CACHE = HERE / "cache"
WORK = HERE / "work"
RESULTS = HERE / "results"
CATALOG = REPO / "registry" / "catalog.toml"
SCENARIOS = REPO / "registry" / "scenarios"
SOURCIFY = "https://sourcify.dev/server/v2/contract"
PLACEHOLDER_NATIVE = "0x1"

# One line per cause: what it is, the suggested fix, rough difficulty.
# Keys are classification causes produced by classify(); blocked codes use
# their HD code. Filled from the survey's findings; unknown causes print "?".
CAUSES: dict[str, tuple[str, str]] = {}
CAUSES_FILE = HERE / "causes.toml"


def default_solc() -> str:
    text = (REPO / "crates/hd-solc/src/lib.rs").read_text()
    m = re.search(r'DEFAULT_VERSION: &str = "([0-9.]+)"', text)
    return m.group(1) if m else "0.8.38"


def scenario(slug: str) -> tuple[str, list[str]] | None:
    """registry/scenarios/<slug>.scenario as (constructor args, calls): the
    `deploy <args>` line and every other step, comments dropped."""
    p = SCENARIOS / f"{slug}.scenario"
    if not p.exists():
        return None
    args, calls = "", []
    for line in p.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        if line == "deploy" or line.startswith("deploy "):
            args = line[len("deploy"):].strip()
        else:
            calls.append(line)
    return args, calls


def load_list(only: list[str] | None) -> list[dict]:
    """The survey's contracts: the catalog entries with a [contract.survey] table."""
    entries = []
    for c in tomllib.loads(CATALOG.read_text())["contract"]:
        s = c.get("survey")
        if not s:
            continue
        e = {"name": s["name"], "slug": c["slug"], "chain": c.get("chain", 1), "address": c["address"],
             "kind": c.get("kind", ""), "solc": s.get("solc"), "contract": s.get("contract"), "why": s.get("why", "")}
        for k in ("proxy",):
            if c.get(k):
                e[k] = c[k]
        if s.get("notes"):
            e["notes"] = s["notes"]
        sc = scenario(c["slug"])
        if sc:
            e["smoke_args"], e["smoke_calls"] = sc
        entries.append(e)
    if only:
        want = set(only)
        entries = [e for e in entries if e["name"] in want]
        missing = want - {e["name"] for e in entries}
        if missing:
            sys.exit(f"unknown contract(s): {', '.join(sorted(missing))}")
    return entries


def get_json(url: str, timeout: int = 120) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "hyperdrive-survey"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


def sourcify(chain: int, address: str, fields: str) -> dict:
    return get_json(f"{SOURCIFY}/{chain}/{address}?fields={fields}")


def fetch(e: dict) -> dict:
    """Sourcify sources, compilation and metadata, cached."""
    CACHE.mkdir(parents=True, exist_ok=True)
    path = CACHE / f"{e['chain']}-{e['address'].lower()}.json"
    if path.exists():
        return json.loads(path.read_text())
    d = sourcify(e["chain"], e["address"], "sources,compilation,metadata,proxyResolution")
    path.write_text(json.dumps(d))
    return d


def proxy_points_here(e: dict) -> bool | None:
    if not e.get("proxy"):
        return None
    try:
        p = sourcify(e["chain"], e["proxy"], "proxyResolution").get("proxyResolution") or {}
    except Exception:
        return None
    impls = {(i.get("address") or "").lower() for i in p.get("implementations") or []}
    return e["address"].lower() in impls


def unit_path(name: str) -> str:
    # Absolute source unit names (/usr/src/app/...) are stored relative to the project.
    return name.lstrip("/")


def layout(e: dict, d: dict) -> tuple[Path, str, str]:
    """Write the sources as a hyperdrive project; return (root, target file, contract)."""
    root = WORK / e["name"]
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    for name, s in d["sources"].items():
        p = root / unit_path(name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(s["content"])
    settings = d["metadata"]["settings"]
    remaps = []
    for r in settings.get("remappings", []):
        remaps.append(r[1:] if r.startswith(":") else r)
    (root / "remappings.txt").write_text("".join(r + "\n" for r in remaps))
    # Anchor the project root here (hyperdrive looks upward for hyperdrive.toml).
    (root / "hyperdrive.toml").write_text("")
    # The deployment's evmVersion (hyperdrive reads foundry.toml's evm_version).
    if settings.get("evmVersion"):
        (root / "foundry.toml").write_text(f'[profile.default]\nevm_version = "{settings["evmVersion"]}"\n')
    target_file, contract = next(iter(settings["compilationTarget"].items()))
    return root, unit_path(target_file), contract


def run_cmd(args: list[str], cwd: Path, timeout: int) -> dict:
    t = time.monotonic()
    p = subprocess.Popen(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         start_new_session=True, env={**os.environ, "NO_COLOR": "1"})
    try:
        out, err = p.communicate(timeout=timeout)
        code = p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        code = "timeout"
    return {"exit": code, "seconds": round(time.monotonic() - t, 1), "stdout": out, "stderr": err}


def tail(text: str, n: int = 12) -> str:
    lines = [l for l in text.splitlines() if l.strip()]
    return "\n".join(lines[-n:])


def source_line(root: Path, location: str) -> str:
    m = re.match(r"(.+):(\d+):(\d+)$", location)
    if not m:
        return ""
    try:
        lines = (root / m.group(1)).read_text().splitlines()
        return lines[int(m.group(2)) - 1].strip()[:160]
    except Exception:
        return ""


def error_kind(r: dict) -> str:
    text = r["stderr"] + r["stdout"]
    if r["exit"] == "timeout":
        return "timeout"
    if "panicked" in text:
        return "panic"
    if "has no selector dispatcher" in text:
        return "class-size-no-dispatcher"
    if "could not be split under Starknet's class size limit" in text or "class size limit" in text:
        return "class-size"
    if "UnimplementedFeatureError" in text:
        return "solc-ir-unimplemented"
    if "InternalCompilerError" in text:
        return "solc-ice"
    if "too deep in the stack" in text or "StackTooDeep" in text:
        return "solc-stack-too-deep"
    if "is not supported by the lowering" in text:
        return "lowering-unsupported"
    if "solc reported errors" in text or "solc failed" in text:
        if re.search(r"Source file requires different compiler version|pragma", text):
            return "solc-version"
        return "solc-error"
    if "could not parse solc's Yul" in text:
        return "yul-parse"
    if "is not an official release" in text:
        return "solc-unavailable"
    return "error"


def summarize_check(root: Path, r: dict) -> dict:
    s = {"exit": r["exit"], "seconds": r["seconds"]}
    try:
        j = json.loads(r["stdout"])
    except Exception:
        s["ok"] = False
        s["error_kind"] = error_kind(r)
        s["error"] = tail(r["stderr"] or r["stdout"])
        return s
    s["ok"] = True
    s["clean"] = j.get("clean")
    s["exact_ops"] = j.get("exact_ops")
    fs = j.get("findings", [])
    tiers = collections.Counter(f["tier"] for f in fs)
    s["tiers"] = dict(tiers)
    s["codes"] = {t: dict(collections.Counter(f["code"] for f in fs if f["tier"] == t).most_common())
                  for t in ("blocked", "divergent", "mapped", "exact") if tiers.get(t)}
    seen = set()
    s["blocked"] = []
    for f in fs:
        if f["tier"] != "blocked":
            continue
        key = (f["code"], f["location"])
        if key in seen:
            continue
        seen.add(key)
        s["blocked"].append({"code": f["code"], "location": f["location"], "line": source_line(root, f["location"]),
                             "detail": f.get("detail")})
    s["findings"] = fs
    return s


def config_for(findings: list[dict]) -> tuple[str, list[str], int]:
    """hyperdrive.toml acknowledging every divergent code and linking HD0172 addresses."""
    div = sorted({f["code"] for f in findings if f["tier"] == "divergent"})
    addrs = []
    for f in findings:
        if f["code"] != "HD0172":
            continue
        lit = f.get("literal")
        if not lit:
            continue
        for a in ["0x" + lit[2:].rjust(40, "0")]:
            if a.lower() not in {x.lower() for x in addrs}:
                addrs.append(a)
    out = ["[acknowledge]"]
    out += [f'{c} = "survey: auto-acknowledged to measure the build"' for c in div]
    if addrs:
        out.append("\n[links]")
        out += [f'SURVEY_{a[2:10].upper()} = {{ evm = "{a}", native = "{PLACEHOLDER_NATIVE}" }}' for a in addrs]
    return "\n".join(out) + "\n", div, len(addrs)


def casm_sizes(root: Path, contract: str) -> dict[str, int]:
    out = root / "out" / contract
    infra = {"HdRegistry"}
    sizes = {}
    for p in sorted(out.glob("*.compiled_contract_class.json")):
        cls = p.name.removesuffix(".compiled_contract_class.json")
        if cls in infra or cls.startswith("HdPrecompiles") or cls.startswith("HdAbi") or cls.startswith("Hd"):
            continue
        try:
            sizes[cls] = len(json.loads(p.read_text())["bytecode"])
        except Exception:
            pass
    return sizes


def build_one(hd: str, root: Path, target: str, contract: str, v: str, timeouts: dict) -> dict:
    r = run_cmd([hd, "--solc", v, "build", "--contract", contract, target], root, timeouts["build"])
    b = {"attempted": True, "ok": r["exit"] == 0, "exit": r["exit"], "seconds": r["seconds"]}
    if b["ok"]:
        sizes = casm_sizes(root, contract)
        b["classes"] = len(sizes)
        b["casm_felts"] = sizes
        b["max_casm_felts"] = max(sizes.values()) if sizes else None
        b["fits"] = bool(sizes) and max(sizes.values()) <= 81920
        b["hints"] = [l.strip() for l in (r["stderr"] + r["stdout"]).splitlines() if "limit" in l and "hint" in l]
        b["classification"] = "builds" if b["fits"] else (
            "oversize:no-dispatcher" if any("no selector dispatcher" in h for h in b["hints"]) else "oversize")
    else:
        b["error_kind"] = error_kind(r)
        b["error"] = tail(r["stderr"] + "\n" + r["stdout"], 20)
        b["classification"] = "build:" + b["error_kind"]
    for c in (root / "out" / contract).glob("Hd*"):
        c.unlink()  # shared infrastructure classes: identical for every contract, large
    return b


def survey_one(e: dict, hd: str, own_only: bool, timeouts: dict, do_build: bool) -> dict:
    res: dict = {k: e.get(k) for k in ("name", "chain", "address", "proxy", "kind", "contract", "why", "notes")}
    res["expected_solc"] = e.get("solc")
    try:
        d = fetch(e)
    except Exception as ex:
        res["fetch"] = {"ok": False, "error": str(ex)}
        res["classification"] = "fetch"
        return res
    comp = d.get("compilation") or {}
    st = d["metadata"]["settings"]
    full = comp.get("compilerVersion") or d["metadata"]["compiler"]["version"]
    own = full.split("+")[0]
    res["fetch"] = {"ok": True, "match": d.get("match"), "sources": len(d["sources"]),
                    "lines": sum(s["content"].count("\n") for s in d["sources"].values())}
    res["deployed"] = {"solc": full, "viaIR": st.get("viaIR", False), "optimizer": st.get("optimizer"),
                       "evmVersion": st.get("evmVersion"), "libraries": st.get("libraries") or {},
                       "target": comp.get("fullyQualifiedName")}
    res["proxy_points_here"] = proxy_points_here(e)
    root, target, contract = layout(e, d)
    res["target"] = f"{target}:{contract}"
    if e.get("contract") and e["contract"] != contract:
        res["contract_mismatch"] = contract

    versions = [own] if own_only else list(dict.fromkeys([own, default_solc()]))
    res["check"] = {}
    for v in versions:
        r = run_cmd([hd, "--solc", v, "check", "--json", "--contract", contract, target], root, timeouts["check"])
        res["check"][v] = summarize_check(root, r)
    usable = [v for v in versions if res["check"][v].get("ok")]
    res["own_solc_ok"] = res["check"][own].get("ok", False)
    if not usable:
        res["classification"] = res["check"][own].get("error_kind", "error")
        return res
    v = usable[0]
    res["build_solc"] = v
    cfg, acked, links = config_for(res["check"][v]["findings"])
    (root / "hyperdrive.toml").write_text(cfg)
    res["acknowledged"] = acked
    res["placeholder_links"] = links
    r = run_cmd([hd, "--solc", v, "check", "--json", "--contract", contract, target], root, timeouts["check"])
    after = summarize_check(root, r)
    res["check_with_config"] = {k: after.get(k) for k in ("ok", "clean", "tiers", "codes", "blocked", "error_kind", "error")}
    blocked = sorted({b["code"] for b in after.get("blocked", [])})
    if blocked:
        res["classification"] = "blocked:" + ",".join(blocked)
        res["build"] = {"attempted": False}
        return res
    if not do_build:
        res["classification"] = "check-clean (build skipped)"
        return res
    b = build_one(hd, root, target, contract, v, timeouts)
    res["build"] = b
    res["classification"] = b["classification"]
    # Over the class size limit with the typed ABI: measure without it.
    if b.get("error_kind") == "class-size":
        (root / "hyperdrive.toml").write_text(cfg + "\n[abi]\ntyped = false\n")
        res["build_untyped"] = build_one(hd, root, target, contract, v, timeouts)
        (root / "hyperdrive.toml").write_text(cfg)
    # Did not fit or failed: also try the other solc version that checks, if any.
    others = [x for x in usable if x != v]
    if not b.get("fits") and others:
        res["build_alt"] = build_one(hd, root, target, contract, others[0], timeouts)
        res["build_alt"]["solc"] = others[0]
    return res


def save(res: dict) -> None:
    RESULTS.mkdir(parents=True, exist_ok=True)
    slim = json.loads(json.dumps(res))
    for k in slim.get("check", {}).values():
        k.pop("findings", None)
    (RESULTS / f"{res['name']}.json").write_text(scrub(json.dumps(slim, indent=2)) + "\n")


def scrub(text: str) -> str:
    """Machine-specific paths out of committed results."""
    home = str(Path.home())
    for prefix in (str(WORK), str(WORK).replace(home, "~", 1)):
        text = text.replace(prefix, "work")
    return text.replace(home, "~")


def cmd_resolve(args) -> None:
    rows = []

    def one(e):
        try:
            d = sourcify(e["chain"], e["address"], "compilation,proxyResolution")
        except Exception as ex:
            return e, None, str(ex), None
        return e, d, None, proxy_points_here(e)

    with cf.ThreadPoolExecutor(8) as ex:
        for e, d, err, here in ex.map(one, load_list(args.only)):
            if err:
                rows.append(f"{e['name']}: ERROR {err}")
                continue
            c = d.get("compilation") or {}
            v = (c.get("compilerVersion") or "").split("+")[0]
            flags = []
            if e.get("solc") and v != e["solc"]:
                flags.append(f"solc {v} != listed {e['solc']}")
            if e.get("contract") and c.get("name") != e["contract"]:
                flags.append(f"contract {c.get('name')} != listed {e['contract']}")
            if c.get("language") != "Solidity" or not v.startswith("0.8."):
                flags.append("not Solidity 0.8")
            if here is False:
                flags.append("proxy no longer points here")
            rows.append(f"{e['name']}: {d.get('match')} {c.get('fullyQualifiedName')} solc {v}"
                        + ("  [" + "; ".join(flags) + "]" if flags else "  ok"))
    print("\n".join(rows))


def cmd_run(args) -> None:
    hd = args.hyperdrive or str(REPO / "target/release/hyperdrive")
    if not Path(hd).exists():
        sys.exit(f"no hyperdrive binary at {hd}; run `cargo build --release -p hyperdrive` or pass --hyperdrive")
    entries = load_list(args.only)
    timeouts = {"check": args.check_timeout, "build": args.build_timeout}

    def go(e):
        t = time.monotonic()
        try:
            res = survey_one(e, hd, args.own_only, timeouts, not args.no_build)
        except Exception as ex:
            res = {"name": e["name"], "address": e["address"], "kind": e.get("kind"), "classification": "harness-error",
                   "error": repr(ex)}
        res["total_seconds"] = round(time.monotonic() - t, 1)
        save(res)
        print(f"{e['name']}: {res['classification']} ({res['total_seconds']}s)", flush=True)
        if args.clean:
            shutil.rmtree(WORK / e["name"], ignore_errors=True)
        return res

    with cf.ThreadPoolExecutor(args.jobs) as ex:
        list(ex.map(go, entries))
    cmd_report(args)


def alt(r: dict) -> str:
    out = []
    for key, label in (("build_untyped", "untyped ABI"), ("build_alt", None)):
        a = r.get(key)
        if not a:
            continue
        label = label or a.get("solc")
        if a.get("ok"):
            out.append(f"{label}: {a['classification']}, {a.get('classes')} classes, max {a.get('max_casm_felts')}")
        else:
            out.append(f"{label}: {a.get('classification')}")
    return "; ".join(out)


def reclassify(r: dict) -> dict:
    """Recompute error kinds from the stored error text (classification rules may have changed)."""
    b = r.get("build") or {}
    if b.get("attempted") and not b.get("ok") and b.get("error") is not None:
        b["error_kind"] = error_kind({"exit": b.get("exit"), "stderr": b["error"], "stdout": ""})
        r["classification"] = "build:" + b["error_kind"]
    for c in (r.get("check") or {}).values():
        if not c.get("ok") and c.get("error") is not None:
            c["error_kind"] = error_kind({"exit": c.get("exit"), "stderr": c["error"], "stdout": ""})
    if not any(c.get("ok") for c in (r.get("check") or {}).values()) and r.get("check"):
        own = ((r.get("deployed") or {}).get("solc") or "").split("+")[0]
        r["classification"] = (r["check"].get(own) or {}).get("error_kind", "error")
    return r


def fmt_codes(c: dict | None, n: int = 3) -> str:
    if not c:
        return ""
    return ", ".join(f"{k}x{v}" if v > 1 else k for k, v in list(c.items())[:n])


def cmd_report(args) -> None:
    order = [e["name"] for e in load_list(None)]
    results = []
    for n in order:
        p = RESULTS / f"{n}.json"
        if p.exists():
            results.append(reclassify(json.loads(p.read_text())))
    causes = tomllib.loads(CAUSES_FILE.read_text()) if CAUSES_FILE.exists() else {}
    dv = default_solc()
    L = ["# M12a compile survey", "",
         "Generated by `uv run scripts/survey/survey.py report` from results/*.json. Rerun everything with",
         "`uv run scripts/survey/survey.py run` (see the script's docstring).", "",
         f"hyperdrive's pinned solc: {dv}. \"own\" is the solc version the contract was deployed with.",
         "The survey acknowledges every divergent finding and links every unlinked hard-coded address",
         "(HD0172) to a placeholder native address, to measure how far the build gets.",
         "Build s is the wall time of `hyperdrive build`; it depends on hyperdrive's compile cache",
         "(~/.hyperdrive/cache), so a first run on a machine is slower.", "",
         "| Contract | Kind | Deployed solc | viaIR | check own | check " + dv + " | Blocked | Top divergent | Top mapped | Build | Classes | Max CASM felts | Build s | Result | Other solc build |",
         "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in results:
        dep = r.get("deployed") or {}
        own = (dep.get("solc") or "").split("+")[0]
        ch = r.get("check") or {}

        def cs(v):
            c = ch.get(v)
            if not c:
                return "-"
            if not c.get("ok"):
                return c.get("error_kind", "error")
            return "clean" if c.get("clean") else "findings"

        src = ch.get(r.get("build_solc") or "", {})
        cwc = r.get("check_with_config") or {}
        blocked = fmt_codes((cwc.get("codes") or src.get("codes") or {}).get("blocked"), 4)
        div = fmt_codes((src.get("codes") or {}).get("divergent"))
        mapped = fmt_codes((src.get("codes") or {}).get("mapped"))
        b = r.get("build") or {}
        build = "-" if not b.get("attempted") else ("ok" if b.get("ok") else b.get("error_kind", "failed"))
        L.append(f"| {r['name']} | {r.get('kind', '')} | {own} | {'yes' if dep.get('viaIR') else 'no'} | {cs(own)} | "
                 f"{cs(dv) if own != dv else 'same'} | {blocked} | {div} | {mapped} | {build} | {b.get('classes', '')} | "
                 f"{b.get('max_casm_felts') or ''} | {b.get('seconds', '') if b.get('attempted') else ''} | {r.get('classification')} | {alt(r)} |")
    n = len(results)
    if not n:
        (RESULTS / "README.md").write_text("\n".join(L) + "\n")
        return
    own_ok = sum(1 for r in results if r.get("own_solc_ok"))
    any_ok = sum(1 for r in results if any(c.get("ok") for c in (r.get("check") or {}).values()))
    clean_raw = sum(1 for r in results if (r.get("check") or {}).get(r.get("build_solc") or "", {}).get("clean"))
    no_blocked = sum(1 for r in results if r.get("check_with_config", {}).get("ok") and not r["check_with_config"].get("blocked"))
    built = sum(1 for r in results if (r.get("build") or {}).get("ok"))
    fits = sum(1 for r in results if (r.get("build") or {}).get("fits"))
    fits_any = sum(1 for r in results if any((r.get(k) or {}).get("fits") for k in ("build", "build_alt", "build_untyped")))
    pct = lambda k: f"{k}/{n} ({100 * k / n:.0f}%)"
    L += ["", "## Aggregate", "",
          f"- Sources fetched: {pct(sum(1 for r in results if (r.get('fetch') or {}).get('ok')))}",
          f"- `check` runs with the deployed solc version: {pct(own_ok)}; with any tried version: {pct(any_ok)}",
          f"- Checks clean as-is (no blocked, no unacknowledged divergent): {pct(clean_raw)}",
          f"- No blocked finding (divergent acknowledged, hard-coded addresses linked): {pct(no_blocked)}",
          f"- Builds: {pct(built)}",
          f"- Builds and every class fits 81,920 CASM felts: {pct(fits)}",
          f"- Fits with the deployed or the pinned solc, or without the typed ABI: {pct(fits_any)}", ""]
    # solc versions.
    kinds = collections.Counter()
    for r in results:
        own = ((r.get("deployed") or {}).get("solc") or "").split("+")[0]
        if own == dv:
            continue
        c = (r.get("check") or {}).get(dv) or {}
        kinds["ok" if c.get("ok") else c.get("error_kind", "not run")] += 1
    via = sum(1 for r in results if (r.get("deployed") or {}).get("viaIR"))
    L += ["## solc versions", "",
          f"- Deployed with viaIR: {pct(via)} (hyperdrive always compiles via IR, optimizer runs 200).",
          f"- With hyperdrive's pinned solc {dv} instead of the deployed one: "
          + ", ".join(f"{k} {v}" for k, v in kinds.most_common()) + ".", ""]
    # Divergent codes: how many contracts need each acknowledged.
    div = collections.Counter()
    for r in results:
        for c in ((r.get("check") or {}).get(r.get("build_solc") or "", {}).get("codes") or {}).get("divergent", {}):
            div[c] += 1
    if div:
        L += ["## Divergent findings (acknowledged by the survey to measure the build)", "",
              "| Code | Contracts |", "|---|---|"] + [f"| {c} | {k} |" for c, k in div.most_common()] + [""]
    smoke = RESULTS / "smoke.json"
    if smoke.exists():
        L += ["## Smoke runs (`survey.py smoke`: hyperdrive diff, Cairo against revm)", "",
              "| Contract | solc | Calls | Result |", "|---|---|---|---|"]
        for name, s in json.loads(smoke.read_text()).items():
            calls = "; ".join(f"`{c}`" for c in s["calls"])
            L.append(f"| {name} | {s.get('solc', '')} | {calls} | {s['summary']} |")
        L.append("")
    # Blocking causes ranked by contracts blocked.
    block = collections.defaultdict(list)
    for r in results:
        cl = r.get("classification") or ""
        if cl.startswith("blocked:"):
            for c in cl.split(":", 1)[1].split(","):
                block[c].append(r["name"])
        elif cl not in ("builds",):
            block[cl].append(r["name"])
    L += ["## Blocking causes, ranked by contracts blocked", "",
          "A contract counts once per cause; a contract with several blocked codes appears under each.", "",
          "| Cause | Contracts | Which | Suggested fix | Difficulty |", "|---|---|---|---|---|"]
    for c, names in sorted(block.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        info = causes.get(c, {})
        L.append(f"| {c} | {len(names)} | {', '.join(names)} | {info.get('fix', '?')} | {info.get('difficulty', '?')} |")
    # Blocked findings with one Solidity line each.
    L += ["", "## Blocked findings", ""]
    for r in results:
        bl = (r.get("check_with_config") or {}).get("blocked") or []
        if not bl:
            continue
        L.append(f"### {r['name']}")
        L.append("")
        seen = collections.Counter()
        for x in bl:
            seen[x["code"]] += 1
            if seen[x["code"]] > 3:
                continue
            L.append(f"- {x['code']} `{x['location']}`: `{x['line']}`")
        for c, k in seen.items():
            if k > 3:
                L.append(f"- {c}: {k - 3} more")
        L.append("")
    # Failures that are not findings.
    errs = [r for r in results if (r.get("build") or {}).get("error") or any(
        not c.get("ok") for c in (r.get("check") or {}).values())]
    if errs:
        L += ["## Errors", ""]
        for r in errs:
            for v, c in (r.get("check") or {}).items():
                if not c.get("ok"):
                    L += [f"### {r['name']}: check with solc {v} ({c.get('error_kind')})", "", "```",
                          (c.get("error") or "")[-1500:], "```", ""]
            b = r.get("build") or {}
            if b.get("error"):
                L += [f"### {r['name']}: build ({b.get('error_kind')})", "", "```", b["error"][-2000:], "```", ""]
    (RESULTS / "README.md").write_text("\n".join(L) + "\n")
    print(f"wrote {RESULTS / 'README.md'}")


def cmd_smoke(args) -> None:
    """`hyperdrive diff` (Cairo against revm) of each entry's registry scenario; needs `run` first.
    With --only, the other entries' earlier results in smoke.json are kept."""
    hd = args.hyperdrive or str(REPO / "target/release/hyperdrive")
    entries = [e for e in load_list(args.only) if e.get("smoke_calls")]

    def one(e):
        r = json.loads((RESULTS / f"{e['name']}.json").read_text())
        if r.get("classification") != "builds":
            return e["name"], {"calls": e["smoke_calls"], "summary": f"not run: {r.get('classification')}"}
        root = WORK / e["name"]
        target, contract = r["target"].rsplit(":", 1)
        v = r.get("build_solc") or default_solc()
        res = run_cmd([hd, "--solc", v, "diff", "--contract", contract, "--args", e.get("smoke_args", ""), target,
                       *e["smoke_calls"]], root, args.build_timeout)
        text = res["stderr"] + "\n" + res["stdout"]
        found = [l.strip() for l in text.splitlines() if re.search(r"identical behaviour|mismatch|^error", l.strip())]
        last = found[-1] if found else tail(text, 3)
        (WORK / e["name"] / "smoke.log").write_text(text)
        print(f"{e['name']}: {last}", flush=True)
        return e["name"], {"solc": v, "exit": res["exit"], "seconds": res["seconds"], "calls": e["smoke_calls"],
                           "summary": last}

    path = RESULTS / "smoke.json"
    out = json.loads(path.read_text()) if args.only and path.exists() else {}
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        for name, res in pool.map(one, entries):
            out[name] = res
    order = [e["name"] for e in load_list(None)]
    out = {n: out[n] for n in order if n in out}
    RESULTS.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(out, indent=2) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("resolve", help="re-check every entry on Sourcify")
    a.add_argument("--only", type=lambda s: s.split(","))
    a = sub.add_parser("run", help="fetch, check and build; write results/")
    a.add_argument("--only", type=lambda s: s.split(","))
    a.add_argument("--jobs", type=int, default=2)
    a.add_argument("--hyperdrive")
    a.add_argument("--own-only", action="store_true", help="only the deployed solc version, not the pinned default too")
    a.add_argument("--no-build", action="store_true")
    a.add_argument("--clean", action="store_true", help="delete work/<name> after each contract")
    a.add_argument("--check-timeout", type=int, default=600)
    a.add_argument("--build-timeout", type=int, default=1800)
    a = sub.add_parser("smoke", help="hyperdrive diff (Cairo vs revm) of each contract's registry scenario")
    a.add_argument("--only", type=lambda s: s.split(","))
    a.add_argument("--jobs", type=int, default=2)
    a.add_argument("--hyperdrive")
    a.add_argument("--build-timeout", type=int, default=1800)
    sub.add_parser("report", help="rewrite results/README.md")
    args = ap.parse_args()
    {"resolve": cmd_resolve, "run": cmd_run, "report": cmd_report, "smoke": cmd_smoke}[args.cmd](args)


if __name__ == "__main__":
    main()
