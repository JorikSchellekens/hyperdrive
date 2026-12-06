#!/usr/bin/env python3
"""Generate the assertion parts of hyperdrive's minimal forge-std
(runtime/forge/forge-std/src/{Vm,StdAssertions}.sol): one Vm declaration
and one forwarding StdAssertions function per signature, the same
signatures as Foundry's forge-std. Run from the repository root:
    python3 scripts/forge-std-mini.py
"""
import re
import subprocess
from pathlib import Path

SCALARS = ["bool", "uint256", "int256", "address", "bytes32", "string", "bytes"]
ARRAYS = ["bool[]", "uint256[]", "int256[]", "address[]", "bytes32[]"]
ORDERED = ["uint256", "int256"]


def loc(t):
    return " memory" if t in ("string", "bytes") or t.endswith("[]") else ""


def cd(t):
    return " calldata" if t in ("string", "bytes") or t.endswith("[]") else ""


sigs = []  # (name, [types])
for n in ["assertTrue", "assertFalse"]:
    sigs += [(n, ["bool"]), (n, ["bool", "string"])]
for n in ["assertEq", "assertNotEq"]:
    for t in SCALARS + ARRAYS:
        sigs += [(n, [t, t]), (n, [t, t, "string"])]
for n in ["assertGt", "assertGe", "assertLt", "assertLe"]:
    for t in ORDERED:
        sigs += [(n, [t, t]), (n, [t, t, "string"])]
for n in ["assertEqDecimal", "assertNotEqDecimal", "assertGtDecimal", "assertGeDecimal", "assertLtDecimal", "assertLeDecimal"]:
    for t in ORDERED:
        sigs += [(n, [t, t, "uint256"]), (n, [t, t, "uint256", "string"])]
for n in ["assertApproxEqAbs", "assertApproxEqRel"]:
    for t in ORDERED:
        sigs += [(n, [t, t, "uint256"]), (n, [t, t, "uint256", "string"])]
for n in ["assertApproxEqAbsDecimal", "assertApproxEqRelDecimal"]:
    for t in ORDERED:
        sigs += [(n, [t, t, "uint256", "uint256"]), (n, [t, t, "uint256", "uint256", "string"])]

vm, asserts = [], []
for name, types in sigs:
    if name in ("assertTrue", "assertFalse"):
        ps = ["bool condition"] + (["string calldata err"] if len(types) == 2 else [])
        ps_mem = ["bool condition"] + (["string memory err"] if len(types) == 2 else [])
        args = ["condition"] + (["err"] if len(types) == 2 else [])
    else:
        names = ["left", "right"]
        rest = types[2:]
        extra = []
        if name.startswith("assertApproxEqAbs"):
            extra = ["maxDelta"]
        elif name.startswith("assertApproxEqRel"):
            extra = ["maxPercentDelta"]
        if name.endswith("Decimal"):
            extra = extra + ["decimals"]
        if rest and rest[-1] == "string":
            extra = extra + ["err"]
        names = names + extra
        ps = [f"{t}{cd(t)} {n}" for t, n in zip(types, names)]
        ps_mem = [f"{t}{loc(t)} {n}" for t, n in zip(types, names)]
        args = names
    vm.append(f"    function {name}({', '.join(ps)}) external pure;")
    asserts.append(
        f"    function {name}({', '.join(ps_mem)}) internal pure virtual {{\n"
        f"        vm.{name}({', '.join(args)});\n    }}\n"
    )

root = Path("runtime/forge/forge-std/src")
for f, marker, lines in [
    (root / "Vm.sol", "ASSERTIONS", vm),
    (root / "StdAssertions.sol", "ASSERTIONS", asserts),
]:
    text = f.read_text()
    begin, end = f"// BEGIN GENERATED {marker}", f"// END GENERATED {marker}"
    pat = re.compile(re.escape(begin) + r".*?" + re.escape(end), re.S)
    text = pat.sub(begin + "\n" + "\n".join(lines) + "\n    " + end, text)
    f.write_text(text)
    print(f"wrote {len(lines)} functions into {f}")

# The selector table of runtime/forge.cairo: every cheatcode it implements
# generically, as `op * 10000 + kind * 100 + flags` (flags: 1 err, 2 decimals).
# Needs Foundry's `cast` for the selectors.
OPS = {"assertEq": 1, "assertNotEq": 2, "assertGt": 3, "assertGe": 4, "assertLt": 5, "assertLe": 6,
       "assertTrue": 7, "assertFalse": 8, "assertApproxEqAbs": 9, "assertApproxEqRel": 10}
KINDS = {"bool": 1, "uint256": 2, "int256": 3, "address": 4, "bytes32": 5, "string": 6, "bytes": 7}
for t in list(KINDS):
    if t not in ("string", "bytes"):
        KINDS[t + "[]"] = 10 + KINDS[t]

table = []  # (signature, code)
for name, types in sigs:
    base = name.removesuffix("Decimal")
    code = OPS[base] * 10000 + KINDS[types[0]] * 100
    if name.endswith("Decimal"):
        code += 2
    unary = name in ("assertTrue", "assertFalse")
    n_values = 1 if unary else 2 + base.startswith("assertApprox") + name.endswith("Decimal")
    if len(types) > n_values:
        code += 1
    table.append((f"{name}({','.join(types)})", code))
for t in ["address", "bytes", "bytes32", "bool", "uint256", "int256"]:
    table.append((f"toString({t})", 20 * 10000 + KINDS[t] * 100))
table += [("assume(bool)", 210000), ("getBlockTimestamp()", 220000), ("getBlockNumber()", 230000),
          ("pauseGasMetering()", 240000), ("resumeGasMetering()", 240000),
          ("computeCreateAddress(address,uint256)", 250000),
          ("computeCreate2Address(bytes32,bytes32,address)", 260000),
          ("computeCreate2Address(bytes32,bytes32)", 270000)]

lines = []
for sig, code in table:
    sel = subprocess.run(["cast", "sig", sig], capture_output=True, text=True, check=True).stdout.strip()
    lines.append(f"    if sel == {sel} {{ // {sig}\n        return {code};\n    }}")
f = Path("runtime/forge.cairo")
text = f.read_text()
begin, end = "// BEGIN GENERATED TABLE", "// END GENERATED TABLE"
pat = re.compile(re.escape(begin) + r".*?" + re.escape(end), re.S)
text = pat.sub(begin + "\n" + "\n".join(lines) + "\n    " + end, text)
f.write_text(text)
print(f"wrote {len(lines)} selectors into {f}")
