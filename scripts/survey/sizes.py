# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Where the CASM felts of the survey's classes go.

    HD_DUMP_SIERRA=hdsz.sierra uv run scripts/survey/survey.py run ...   # builds write work/<name>/hdsz.<Class>.casm_attr
    uv run scripts/survey/sizes.py                                        # table over every built contract
    uv run scripts/survey/sizes.py --only PEPE,Permit2 --top 30           # and the largest functions

`hyperdrive build` with HD_DUMP_SIERRA=<file> writes, per class, the CASM felts
of every (Sierra function, stack of source functions it was inlined from).
Each felt is put in one bucket:

  runtime        a runtime library function (rt::, core::) compiled out of line
  rt-inlined     runtime library code Cairo inlined into lowered contract code
  abi            typed ABI glue: the typed entry points' wrappers, __hd_fast, rt::abi
  entry          the other entry points and glue (__evm_*, __hd_exec, routing, constructor wrapper)
  dispatcher     solc's runtime `main` (the selector switch and the case bodies solc inlined)
  body           the other lowered Yul functions of the runtime object
  ctor           the lowered creation object (constructor code)
  children       embedded EVM creation code of contracts this one creates

"dup" is the part of `runtime` + `body` + `dispatcher`-free user functions that
appears in more than one class of the same contract: the same function compiled
again in another class (all copies but the largest are counted).
"""

from __future__ import annotations

import argparse
import collections
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE / "work"
RESULTS = HERE / "results"
BUCKETS = ["runtime", "rt-inlined", "abi", "entry", "dispatcher", "body", "ctor", "children"]


def bucket(fn: str, stack: str) -> str:
    frames = stack.split(" < ")
    if fn.startswith("core::") or "::rt::" in fn:
        return "abi" if "::rt::abi::" in fn else "runtime"
    m = re.match(r"hd_out::c_[a-z0-9_]+::([A-Za-z0-9_]+)::(.*)", fn)
    if not m:
        return "entry"
    module, rest = m.group(1), m.group(2)
    if module == "children":
        return "children"
    if module == "creation":
        return "ctor" if not any("::rt::" in f or f.startswith("core::") for f in frames[:1]) else "rt-inlined"
    if module == "runtime" or module.startswith("runtime_p"):
        inner = frames[0]
        if "::rt::" in inner or inner.startswith("core::"):
            # Inlined from the runtime library (or core) into contract code.
            # Typed-ABI helpers count as abi.
            return "abi" if any("::rt::abi::" in f for f in frames) else "rt-inlined"
        return "dispatcher" if rest.startswith("main") else "body"
    # The contract module (entry points) or a part / constructor class module.
    if "__wrapper__" in rest:
        name = rest.split("__wrapper__", 1)[1]
        return "entry" if name.startswith("__") else "abi"
    if rest.startswith("__hd_fast") or rest.startswith("__hd_abi_class"):
        return "abi"
    if any("::rt::abi::" in f for f in frames):
        return "abi"
    if not rest.startswith("__") and rest not in {"constructor", "run_constructor", "start_constructor", "route", "part_class"} \
            and not module.endswith("_Ctor") and not re.search(r"_P\d+$", module):
        # Typed external functions (snake_case Solidity names).
        return "abi"
    return "entry"


def norm(fn: str) -> str:
    """A function's name with its class-specific module made generic (runtime_p3 -> runtime)."""
    return re.sub(r"::runtime_p\d+::", "::runtime::", fn)


def classes_of(name: str) -> dict[str, int] | None:
    p = RESULTS / f"{name}.json"
    if not p.exists():
        return None
    r = json.loads(p.read_text())
    b = r.get("build") or {}
    return b.get("casm_felts") if b.get("ok") else None


def analyse(name: str, prefix: str):
    sizes = classes_of(name)
    if not sizes:
        return None
    per_bucket = collections.Counter()
    per_fn_class = collections.defaultdict(dict)  # normalized fn -> class -> felts
    rows = []
    missing = []
    for cls, total in sizes.items():
        f = WORK / name / f"{prefix}.{cls}.casm_attr"
        if not f.exists():
            missing.append(cls)
            continue
        got = 0
        fn_tot = collections.Counter()
        for line in f.read_text().splitlines():
            n, fn, stack = line.split("\t")
            n = int(n)
            got += n
            b = bucket(fn, stack)
            per_bucket[b] += n
            fn_tot[fn] += n
            rows.append((n, cls, fn, stack, b))
        # Header felts (entry point table etc.) not in any statement.
        per_bucket["entry"] += max(0, total - got)
        for fn, n in fn_tot.items():
            per_fn_class[norm(fn)][cls] = per_fn_class[norm(fn)].get(cls, 0) + n
    dup = collections.Counter()
    for fn, by_cls in per_fn_class.items():
        if len(by_cls) > 1 and not re.search(r"::runtime::main", fn):
            v = sorted(by_cls.values())
            dup["runtime" if (fn.startswith("core::") or "::rt::" in fn) else "contract"] += sum(v[:-1])
    return {"sizes": sizes, "buckets": per_bucket, "dup": dup, "rows": rows, "missing": missing}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", type=lambda s: s.split(","))
    ap.add_argument("--prefix", default="hdsz")
    ap.add_argument("--top", type=int, default=0, help="also list the N largest (class, function) entries")
    ap.add_argument("--json", help="write the per-contract numbers here")
    args = ap.parse_args()
    names = args.only or sorted(p.stem for p in RESULTS.glob("*.json") if p.stem != "smoke")
    total = collections.Counter()
    dup_total = collections.Counter()
    out = {}
    print("| Contract | Classes | Total | " + " | ".join(BUCKETS) + " | dup runtime | dup contract |")
    print("|---" * (len(BUCKETS) + 5) + "|")
    for n in names:
        a = analyse(n, args.prefix)
        if not a:
            continue
        if a["missing"]:
            print(f"<!-- {n}: no attribution for {', '.join(a['missing'])} -->")
            continue
        t = sum(a["sizes"].values())
        total["total"] += t
        total.update(a["buckets"])
        dup_total.update(a["dup"])
        out[n] = {"classes": len(a["sizes"]), "total": t, **a["buckets"], "dup_runtime": a["dup"]["runtime"],
                  "dup_contract": a["dup"]["contract"]}
        print(f"| {n} | {len(a['sizes'])} | {t} | " + " | ".join(str(a["buckets"][b]) for b in BUCKETS)
              + f" | {a['dup']['runtime']} | {a['dup']['contract']} |")
        if args.top:
            for r in sorted(a["rows"], reverse=True)[: args.top]:
                print(f"    {r[0]:6} {r[4]:10} {r[1]:28} {r[2]}  <  {r[3][:160]}")
    t = total["total"] or 1
    print(f"| all ({len(out)}) | | {total['total']} | " + " | ".join(f"{total[b]} ({100 * total[b] / t:.0f}%)" for b in BUCKETS)
          + f" | {dup_total['runtime']} ({100 * dup_total['runtime'] / t:.0f}%) | {dup_total['contract']} ({100 * dup_total['contract'] / t:.0f}%) |")
    if args.json:
        Path(args.json).write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
