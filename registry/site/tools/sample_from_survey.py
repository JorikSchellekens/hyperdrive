#!/usr/bin/env python3
"""Make the site's SAMPLE data from the M12a compile survey.

    uv run registry/site/tools/sample_from_survey.py \
        --survey <checkout>/scripts/survey --hyperdrive <checkout>/target/release/hyperdrive

Reads results/*.json, results/smoke.json, the survey's work/ projects and
their out/<Name>/ASSUMPTIONS.md (all read-only; work/ is copied to a temp
directory before `hyperdrive check --json` runs in it, so findings carry
real file:line locations). Optional per-contract `hyperdrive bench --json`
outputs (--bench NAME=FILE) fill the cost tables.

Everything written is measured by the survey or by those commands. What
nothing measured (deployments, class hashes, attestations, gas without a
bench run) stays null. Nothing is deployed yet, so every status is
`builds` or `failing`.
"""

import argparse
import datetime
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LIMIT = 81920

# survey name -> (slug, protocol, display name). Protocol names are the
# projects' own; the contract name is the Solidity contract.
META = {
    "UniswapV4PoolManager": ("uniswap-v4-pool-manager", "Uniswap v4"),
    "UniswapV4PositionManager": ("uniswap-v4-position-manager", "Uniswap v4"),
    "UniversalRouterV2": ("uniswap-universal-router-v2", "Uniswap"),
    "UniversalRouterV1_2": ("uniswap-universal-router-v1-2", "Uniswap"),
    "Permit2": ("uniswap-permit2", "Uniswap"),
    "BalancerV3Vault": ("balancer-v3-vault", "Balancer v3"),
    "OneInchAggregationRouterV6": ("1inch-aggregation-router-v6", "1inch"),
    "PendleRouterV4": ("pendle-router-v4", "Pendle"),
    "AaveV3Pool": ("aave-v3-pool", "Aave v3"),
    "CompoundIIIComet": ("compound-iii-comet", "Compound III"),
    "MorphoBlue": ("morpho-blue", "Morpho"),
    "SkyUSDS": ("sky-usds", "Sky"),
    "SkySUSDS": ("sky-susds", "Sky"),
    "EthenaUSDe": ("ethena-usde", "Ethena"),
    "EthenaSUSDe": ("ethena-susde", "Ethena"),
    "AaveGHO": ("aave-gho", "Aave"),
    "PayPalPYUSD": ("paypal-pyusd", "PayPal USD"),
    "EigenLayerStrategyManager": ("eigenlayer-strategy-manager", "EigenLayer"),
    "EigenLayerDelegationManager": ("eigenlayer-delegation-manager", "EigenLayer"),
    "EtherFiWeETH": ("etherfi-weeth", "ether.fi"),
    "EtherFiLiquidityPool": ("etherfi-liquidity-pool", "ether.fi"),
    "LidoWithdrawalQueue": ("lido-withdrawal-queue", "Lido"),
    "EntryPointV07": ("erc4337-entrypoint-v0-7", "ERC-4337"),
    "LayerZeroEndpointV2": ("layerzero-endpoint-v2", "LayerZero"),
    "Seaport16": ("seaport-1-6", "OpenSea Seaport"),
    "ENSETHRegistrarController": ("ens-eth-registrar-controller", "ENS"),
    "PEPE": ("pepe", "Pepe"),
    "EIGEN": ("eigen", "EigenLayer"),
    "ENA": ("ena", "Ethena"),
    "ONDO": ("ondo", "Ondo"),
    "WLD": ("wld", "Worldcoin"),
    "ETHFI": ("ethfi", "ether.fi"),
    "PudgyPenguins": ("pudgy-penguins", "Pudgy Penguins"),
    "Azuki": ("azuki", "Azuki"),
}

# Display names where two entries share a Solidity contract name.
NAMES = {"UniversalRouterV2": "UniversalRouter v2", "UniversalRouterV1_2": "UniversalRouter v1.2"}

ANSI = re.compile(r"\x1b\[[0-9;]*m")


def load_toml_contracts(path):
    """The few fields we need from contracts.toml (why), without a TOML dep."""
    out, cur = {}, None
    for line in path.read_text().splitlines():
        if line.strip() == "[[contract]]":
            cur = {}
            continue
        m = re.match(r'^(\w+)\s*=\s*"(.*)"\s*$', line)
        if cur is not None and m:
            cur[m.group(1)] = m.group(2)
            if m.group(1) == "name":
                out[m.group(2)] = cur
    return out


def failure_text(r):
    cls = r.get("classification") or ""
    b = r.get("build") or {}
    if cls == "oversize:no-dispatcher" and b.get("hints"):
        h = b["hints"][0].removeprefix("hint: ")
        return h[0].upper() + h[1:] + "."
    if cls == "build:class-size":
        return ("A class is over Starknet's 81,920 CASM felt limit even after "
                "splitting by function selector.")
    texts = [b.get("error") or ""] + [c.get("error") or "" for c in (r.get("check") or {}).values()]
    for t in texts:
        for line in ANSI.sub("", t).splitlines():
            line = line.strip()
            if line.startswith("error: lowering"):
                return line.removeprefix("error: ").replace("lowering " + r["contract"] + ": ", "The lowering stops: ")
            if "InternalCompilerError" in line:
                return f"solc {r.get('expected_solc')}'s IR code generator crashes on this source ({line})."
    return f"Does not build ({cls})."


def run_check(hd, work, solc, contract, target, tmp, cache=None):
    dst = Path(tmp) / work.name
    if cache and (cache / f"{work.name}.json").exists():
        shutil.copytree(work, dst, ignore=shutil.ignore_patterns("out", "cache"))
        return json.loads((cache / f"{work.name}.json").read_text()), dst
    shutil.copytree(work, dst, ignore=shutil.ignore_patterns("out", "cache"))
    file = target.rsplit(":", 1)[0]
    r = subprocess.run([hd, "--solc", solc, "check", "--json", "--contract", contract, file],
                       cwd=dst, capture_output=True, text=True, timeout=300)
    try:
        data = json.loads(r.stdout)
        if cache:
            cache.mkdir(parents=True, exist_ok=True)
            (cache / f"{work.name}.json").write_text(r.stdout)
        return data, dst
    except json.JSONDecodeError:
        print(f"  check failed: {r.stderr[-400:]}", file=sys.stderr)
        return None, dst


def findings_of(check, root):
    out = []
    for f in check.get("findings", []):
        if f["tier"] not in ("exact", "mapped", "divergent", "blocked"):
            continue
        file = line = snippet = None
        if f.get("location"):
            m = re.match(r"^(.*?):(\d+)(?::\d+)?$", f["location"])
            file, line = (m.group(1), int(m.group(2))) if m else (f["location"], None)
            try:
                src = (root / file).read_text(errors="replace").splitlines()
                snippet = src[line - 1].strip()[:160] if line else None
            except (OSError, IndexError):
                snippet = None
        out.append({"code": f["code"], "tier": f["tier"], "title": f["title"], "file": file,
                    "line": line, "snippet": snippet, "acknowledged": f.get("acknowledged")})
    out.sort(key=lambda x: (x["code"], x["file"] or "", x["line"] or 0))
    return out


def assumptions_of(path):
    if not path.exists():
        return []
    out = []
    for line in path.read_text().splitlines():
        m = re.match(r"^- (A-[A-Z0-9-]+): (.*)$", line)
        if m:
            out.append({"id": m.group(1), "text": m.group(2)})
    return out


def bench_rows(path):
    """hyperdrive bench --json -> schema gas rows (only what it measured)."""
    data = json.loads(Path(path).read_text())
    # Skip the native Cairo baselines and calls that reverted (their cost is
    # not the cost of the call doing its job).
    rows = []
    for c in data.get("calls", []):
        if c.get("scenario") == "native" or not c.get("ok"):
            continue
        rows.append({
            "call": c["call"],
            "evm_gas": c.get("evm_gas"),
            "l2_gas": c.get("l2_gas"),
            "l2_gas_typed": c.get("typed_l2_gas"),
        })
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--survey", required=True, type=Path)
    ap.add_argument("--hyperdrive", required=True)
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "sample-data")
    ap.add_argument("--bench", action="append", default=[], help="NAME=bench.json")
    ap.add_argument("--check-cache", type=Path, help="keep `check --json` outputs here and reuse them")
    ap.add_argument("--version", default="0.1.0")
    ap.add_argument("--commit", default=None)
    args = ap.parse_args()

    toml = load_toml_contracts(args.survey / "contracts.toml")
    smoke = json.loads((args.survey / "results/smoke.json").read_text())
    benches = dict(b.split("=", 1) for b in args.bench)
    (args.out / "contracts").mkdir(parents=True, exist_ok=True)
    summaries = []
    with tempfile.TemporaryDirectory() as tmp:
        for f in sorted((args.survey / "results").glob("*.json")):
            if f.name == "smoke.json":
                continue
            r = json.loads(f.read_text())
            name = r["name"]
            slug, protocol = META[name]
            print(name, file=sys.stderr)
            dep = r.get("deployed") or {}
            target = r.get("target") or dep.get("target")
            b = r.get("build") or {}
            builds = bool(b.get("ok"))
            fits = bool(b.get("fits"))
            status = "builds" if builds and fits else "failing"
            solc = r.get("build_solc")
            check, root = (None, None)
            if solc:
                check, root = run_check(args.hyperdrive, args.survey / "work" / name, solc,
                                        r["contract"], target, tmp, args.check_cache)
            findings = findings_of(check, root) if check else []
            tiers = None
            if check:
                tiers = {"exact": check.get("exact_ops"), "mapped": 0, "divergent": 0, "blocked": 0}
                for x in findings:
                    if x["tier"] != "exact":
                        tiers[x["tier"]] += 1
            classes = [{"name": k, "class_hash": None, "casm_felts": v}
                       for k, v in (b.get("casm_felts") or {}).items()]
            sm = smoke.get(name)
            tests = {"diff_runs": [], "summary": None}
            gas = bench_rows(benches[name]) if name in benches else []
            by_call = {g["call"]: g for g in gas}
            if sm and sm.get("exit") == 0:
                # Gas per diff call only where a bench run measured the same call
                # (bench writes calls without the "sender:" prefix).
                def measured(c):
                    return by_call.get(re.sub(r"^\w+:\s*", "", c), {})
                tests["diff_runs"] = [{"call": c, "match": True, "evm_gas": measured(c).get("evm_gas"),
                                       "l2_gas": measured(c).get("l2_gas")} for c in sm["calls"]]
                tests["summary"] = re.sub(r"^ok ", "", sm["summary"]).split(". EVM gas")[0]
                tests["summary"] = f"Cairo against revm (solc {sm['solc']}): " + tests["summary"]
            outdir = args.survey / "work" / name / "out" / r["contract"]
            src_url = (f"https://sourcify.dev/server/repo-ui/{r['chain']}/{r['address']}"
                       if r["fetch"].get("ok") else None)
            match = r["fetch"].get("match")
            doc = {
                "slug": slug,
                "name": NAMES.get(name, r["contract"]),
                "protocol": protocol,
                "kind": r["kind"],
                "description": (toml.get(name, {}).get("why") or "").rstrip(".") + "." if toml.get(name, {}).get("why") else None,
                "status": status,
                "failure": None if status != "failing" else failure_text(r),
                "ethereum": {
                    "chain_id": r["chain"],
                    "address": r["address"],
                    "proxy": r.get("proxy"),
                    "sourcify": {"exact_match": "full", "match": "partial"}.get(match),
                    "source_url": src_url,
                    "solc": (dep.get("solc") or "").split("+")[0] or None,
                    "optimizer_runs": (dep.get("optimizer") or {}).get("runs"),
                    "via_ir": dep.get("viaIR"),
                    "compilation_target": target,
                },
                "starknet": {
                    "network": "SN_SEPOLIA",
                    "address": None,
                    "alias": None,
                    "deploy_tx": None,
                    "classes": classes,
                    "build_seconds": b.get("seconds"),
                },
                "check": {"tiers": tiers, "findings": findings},
                "assumptions": assumptions_of(outdir / "ASSUMPTIONS.md"),
                "tests": tests,
                "gas": gas,
                "reproduce": f"hyperdrive verify {r['address']}",
                "attestations": [],
            }
            (args.out / "contracts" / f"{slug}.json").write_text(json.dumps(doc, indent=2) + "\n")
            head = next((g for g in gas if g.get("evm_gas") and g.get("l2_gas")), None)
            summaries.append({
                "slug": slug, "name": doc["name"], "protocol": protocol, "kind": r["kind"],
                "status": status,
                "ethereum": {"address": r["address"]},
                "starknet": {"address": None},
                "tiers": tiers,
                "fits": fits,
                "gas_headline": {"call": head["call"], "evm_gas": head["evm_gas"], "l2_gas": head["l2_gas"]} if head else None,
            })
    order = {"deployed": 0, "verified": 1, "builds": 2, "failing": 3}
    summaries.sort(key=lambda s: (order[s["status"]], s["protocol"].lower(), s["name"].lower()))
    index = {
        "generated_at": datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "hyperdrive": {"version": args.version, "commit": args.commit},
        "network": "SN_SEPOLIA",
        "registry_address": None,
        "networks": {"SN_SEPOLIA": {"name": "Starknet Sepolia", "chain_id": "0x534e5f5345504f4c4941",
                                    "rpc": ["https://starknet-sepolia-rpc.publicnode.com", "https://starknet-sepolia.drpc.org"],
                                    "explorer": "https://sepolia.voyager.online", "registry": None, "dev": False}},
        "contracts": summaries,
    }
    (args.out / "index.json").write_text(json.dumps(index, indent=2) + "\n")
    print(f"wrote {len(summaries)} contracts to {args.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
