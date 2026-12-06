#!/usr/bin/env python3
"""Site data for contracts deployed with `hyperdrive deploy` (local testing).

    uv run registry/site/tools/devnet_data.py --rpc http://127.0.0.1:5050/rpc \
        --out /tmp/devnet-data examples/Token.sol examples/Counter.sol
    uv run registry/site/build.py --data /tmp/devnet-data --out /tmp/devnet-site --dev-signer

For each Solidity file it reads the deployment `hyperdrive deploy` recorded
(<dir>/out/<Name>/deployments.json, keyed by the --network given to deploy),
the solc JSON ABI (solc from ~/.hyperdrive/solc), the class ABI hyperdrive
wrote (to check the typed entry point names), and the deploy block from the
node. The network is marked `dev`, so a --dev-signer build offers the devnet
account signer. Standard library only.
"""

import argparse
import json
import re
import subprocess
import sys
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

KEYWORDS = set("""as break const continue else enum extern false fn for if impl implicits let loop match mod mut nopanic of pub ref
return self static struct super trait true type use while in macro crate do dyn move try typeof unsafe where with yield Self""".split())
RESERVED = {"constructor", "__evm_call", "__evm_call_value", "__evm_delegatecall", "__evm_staticcall", "__hd_init", "__hd_immutable",
            "__hd_name", "__hd_alias", "__hd_sload", "__hd_run", "__hd_typed", "__hd_ctor_args", "__hd_ctor", "__hd_part",
            "run_constructor", "start_constructor", "route", "part_class"}


def rpc(url, method, params):
    req = urllib.request.Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
                                 {"content-type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        j = json.load(r)
    if "error" in j:
        raise RuntimeError(f"{method}: {j['error']}")
    return j["result"]


def snake(name):
    """typed.rs `snake`."""
    out = ""
    for i, c in enumerate(name):
        if c == "$":
            out += "_s"
            continue
        if c.isascii() and c.isupper():
            prev = name[i - 1] if i else None
            nxt = name[i + 1] if i + 1 < len(name) else None
            boundary = False
            if prev is not None and (prev.islower() or prev.isdigit()):
                boundary = True
            elif prev is not None and prev.isupper():
                boundary = nxt is not None and nxt.islower()
            if boundary and not out.endswith("_"):
                out += "_"
            out += c.lower()
        else:
            out += c
    return out


def canon(p):
    t = p["type"]
    if t.startswith("tuple"):
        return "(" + ",".join(canon(c) for c in p["components"]) + ")" + t[5:]
    return t


def tag(p, ty=None):
    ty = ty if ty is not None else p["type"]
    m = re.fullmatch(r"(.*)\[(\d*)\]", ty)
    if m:
        inner = tag(p, m.group(1))
        return f"{inner}_array{m.group(2)}" if m.group(2) else f"{inner}_array"
    if ty == "tuple":
        path = (p.get("internalType") or "").removeprefix("struct ")
        path = re.sub(r"\[.*$", "", path)
        return snake(re.sub(r"[^A-Za-z0-9_]", "_", path.split(".")[-1]))
    if ty == "uint":
        return "uint256"
    if ty == "int":
        return "int256"
    return ty


def keccak_sel(sig, solc_dir):
    # Python's hashlib has no keccak256; only needed for colliding names.
    raise SystemExit(f"entry point name for {sig} needs its selector; not supported by this tool")


def entry_points(abi):
    """Solidity signature -> typed Starknet entry point name (typed.rs `generate`)."""
    funcs = [f for f in abi if f.get("type") == "function"]
    count = {}
    for f in funcs:
        count[f["name"]] = count.get(f["name"], 0) + 1
    used = set(RESERVED)
    out = {}
    for f in funcs:
        if any("function" in p["type"] for p in f["inputs"] + f["outputs"]):
            continue
        sig = f'{f["name"]}({",".join(canon(p) for p in f["inputs"])})'
        name = snake(f["name"])
        if name in KEYWORDS:
            name += "_"
        if count[f["name"]] > 1 and f["inputs"]:
            name = name + "_" + "_".join(tag(p) for p in f["inputs"])
        if name.startswith("__") or name in used:
            keccak_sel(sig, None)
        used.add(name)
        out[sig] = name
    return out


def solc_abi(sol, solc):
    r = subprocess.run([solc, "--combined-json", "abi", "--base-path", str(sol.parent), str(sol)], capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr)
    contracts = json.loads(r.stdout)["contracts"]
    for k, v in contracts.items():
        if k.endswith(":" + sol.stem):
            return v["abi"] if isinstance(v["abi"], list) else json.loads(v["abi"])
    sys.exit(f"no contract {sol.stem} in {sol}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sol", nargs="+", type=Path)
    ap.add_argument("--rpc", required=True, help="the --network value given to `hyperdrive deploy` (its RPC URL)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--solc", default=str(Path.home() / ".hyperdrive" / "solc" / "solc-0.8.38"))
    ap.add_argument("--network-key", default="devnet")
    args = ap.parse_args()

    chain_id = rpc(args.rpc, "starknet_chainId", [])
    (args.out / "contracts").mkdir(parents=True, exist_ok=True)
    summaries = []
    registry = None
    for sol in args.sol:
        name = sol.stem
        out_dir = sol.parent / "out" / name
        dep = json.loads((out_dir / "deployments.json").read_text())[args.rpc]
        registry = dep["registry"]
        abi = solc_abi(sol, args.solc)
        eps = entry_points(abi)
        sierra = json.loads((out_dir / f"{name}.contract_class.json").read_text())
        class_abi = sierra["abi"] if isinstance(sierra["abi"], list) else json.loads(sierra["abi"])
        have = {i["name"] for i in class_abi if i.get("type") == "function"}
        missing = [n for n in eps.values() if n not in have]
        if missing:
            sys.exit(f"{name}: computed entry points not in the class ABI: {missing}")
        receipt = rpc(args.rpc, "starknet_getTransactionReceipt", [dep["tx"]])
        slug = f"devnet-{name.lower()}"
        d = {
            "slug": slug, "name": name, "protocol": "hyperdrive examples", "kind": "token" if "Token" in name else "example",
            "description": f"examples/{sol.name}, deployed with `hyperdrive deploy` on a local starknet-devnet.",
            "status": "deployed", "failure": None,
            "ethereum": {"chain_id": None, "address": None, "proxy": None, "sourcify": None, "source_url": None,
                         "solc": "0.8.38", "optimizer_runs": None, "via_ir": None, "compilation_target": f"examples/{sol.name}:{name}"},
            "starknet": {"network": args.network_key, "address": dep["address"], "alias": dep["evm_address"], "deploy_tx": dep["tx"],
                         "deploy_block": receipt.get("block_number"), "classes": [{"name": name, "class_hash": dep["class_hash"], "casm_felts": None}],
                         "build_seconds": None, "entry_points": eps},
            "abi": abi,
            "check": {"tiers": None, "findings": []}, "assumptions": [], "tests": {"diff_runs": []}, "gas": [],
            "reproduce": None, "attestations": [],
        }
        (args.out / "contracts" / f"{slug}.json").write_text(json.dumps(d, indent=1))
        summaries.append({"slug": slug, "name": name, "protocol": d["protocol"], "kind": d["kind"], "status": "deployed",
                          "ethereum": {"address": None}, "starknet": {"address": dep["address"], "alias": dep["evm_address"]},
                          "tiers": None, "fits": True, "gas_headline": None})
    index = {
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "hyperdrive": {"version": "dev", "commit": None},
        "network": args.network_key,
        "registry_address": registry,
        "networks": {args.network_key: {"name": "Local devnet", "chain_id": chain_id, "rpc": [args.rpc], "explorer": None,
                                         "registry": registry, "dev": True}},
        "contracts": summaries,
    }
    (args.out / "index.json").write_text(json.dumps(index, indent=1))
    print(f"wrote {len(summaries)} contracts to {args.out}")


if __name__ == "__main__":
    main()
