"""Generate the `ecdsa` module inside runtime/rt/precompile.cairo (between
its BEGIN/END ecdsa markers): u1 G + u2 Q on secp256k1 and secp256r1
on Cairo's modular-arithmetic builtins (shared circuit engine,
scripts/circuits.py), for ecrecover (0x01) and P256VERIFY (0x100).

    uv run scripts/ecdsa/gen.py runtime/rt/precompile.cairo

Every circuit is fallible: an inverse of zero (a doubling of y = 0, an
addition of +-P to P, a point at infinity on the way) makes it return
None, and the caller then takes the exact syscall path. The affine
formulas are exact whenever no inverse meets zero, so the fast path either
returns the exact sum or nothing.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from circuits import Circ, add, emit, limbs, mul, sub
from circuits import inv as circuit_inv

CURVES = {
    # name: (p, a, b, n, G)
    "k1": (2**256 - 2**32 - 977, 0, 7,
           0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141,
           (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
            0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)),
    "r1": (0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff, -3,
           0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
           0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
           (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
            0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)),
}


# Reference affine arithmetic (None is infinity), for the generator table
# and the self-check below.
def ec_add(P, A, p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    (x1, y1), (x2, y2) = p1, p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        l = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (l * l - x1 - x2) % P
    return (x3, (l * (x1 - x3) - y1) % P)


def ec_mul(P, A, k, pt):
    r = None
    while k:
        if k & 1:
            r = ec_add(P, A, r, pt)
        pt = ec_add(P, A, pt, pt)
        k >>= 1
    return r


fns = []


def curve_fns(name, P, A):
    def tangent(c, t):
        x, y = t
        xx = mul(c, x, x)
        num = add(c, add(c, xx, xx), xx)
        if A % P:
            num = add(c, num, c.const(A))
        l = mul(c, num, circuit_inv(c, add(c, y, y)))
        x3 = sub(c, sub(c, mul(c, l, l), x), x)
        return (x3, sub(c, mul(c, l, sub(c, x, x3)), y))

    def chord(c, t, q):
        l = mul(c, sub(c, q[1], t[1]), circuit_inv(c, sub(c, q[0], t[0])))
        x3 = sub(c, sub(c, mul(c, l, l), t[0]), q[0])
        return (x3, sub(c, mul(c, l, sub(c, t[0], x3)), t[1]))

    def steps(k, adds):
        def build(c):
            t = (c.inp("t.x"), c.inp("t.y"))
            for _ in range(k):
                t = tangent(c, t)
            for v in adds:
                t = chord(c, t, (c.inp(f"{v}.x"), c.inp(f"{v}.y")))
            return list(t)
        return build

    def circuit(fn, sig, build):
        c = Circ(f"{name}_{fn}", P)
        src = emit(c, sig, build(c), "Pt { x: @0@, y: @1@ }", fallible=True)
        fns.append(src.replace(".eval(modulus())", f".eval({name}_modulus())"))

    circuit("dbl", "t: Pt) -> Pt", steps(1, []))
    circuit("add", "t: Pt, p: Pt) -> Pt", steps(0, ["p"]))
    circuit("dbl4", "t: Pt) -> Pt", steps(4, []))
    circuit("dbl4_add", "t: Pt, p: Pt) -> Pt", steps(4, ["p"]))
    circuit("dbl4_add2", "t: Pt, p: Pt, q: Pt) -> Pt", steps(4, ["p", "q"]))


def u384_lit(v):
    l = limbs(v)
    return f"u384 {{ limb0: {l[0]:#x}, limb1: {l[1]:#x}, limb2: {l[2]:#x}, limb3: {l[3]:#x} }}"


tables = []
for name, (P, A, B, N, G) in CURVES.items():
    curve_fns(name, P, A)
    pts, acc = [], None
    for j in range(1, 16):
        acc = ec_add(P, A, acc, G)
        pts.append(acc)
    # Self-check of the reference: n G = O, G on the curve.
    assert (G[1] ** 2 - G[0] ** 3 - A * G[0] - B) % P == 0 and ec_mul(P, A, N, G) is None
    body = ",\n        ".join(f"Pt {{ x: {u384_lit(x)}, y: {u384_lit(y)} }}" for x, y in pts)
    tables.append(f'''fn {name}_modulus() -> CircuitModulus {{
    TryInto::<_, CircuitModulus>::try_into([{", ".join(hex(l) for l in limbs(P))}]).unwrap()
}}

/// j G for j = 1..15.
fn {name}_gtable() -> Span<Pt> {{
    array![
        {body},
    ]
        .span()
}}

/// u1 G + u2 q on {name} for q on the curve, both scalars below n; None
/// when a step is exceptional (then the caller takes the exact path).
pub(crate) fn {name}_mul2(u1: u256, u2: u256, q: Pt) -> Option<Pt> {{
    core::internal::revoke_ap_tracking();
    let gt = {name}_gtable();
    let mut qt: Array<Pt> = array![q, {name}_dbl(q)?];
    let mut j: u32 = 2;
    while j < 15 {{
        qt.append({name}_add(*qt.at(j - 1), q)?);
        j += 1;
    }}
    let (d1, d2) = (nibbles(u1), nibbles(u2));
    let mut acc: Option<Pt> = None;
    let mut i: u32 = 0;
    while i < 64 {{
        let (a, b): (u32, u32) = ((*d1.at(i)).into(), (*d2.at(i)).into());
        acc = match acc {{
            None => if a == 0 && b == 0 {{
                None
            }} else if b == 0 {{
                Some(*gt.at(a - 1))
            }} else if a == 0 {{
                Some(*qt.at(b - 1))
            }} else {{
                Some({name}_add(*gt.at(a - 1), *qt.at(b - 1))?)
            }},
            Some(t) => if a == 0 && b == 0 {{
                Some({name}_dbl4(t)?)
            }} else if b == 0 {{
                Some({name}_dbl4_add(t, *gt.at(a - 1))?)
            }} else if a == 0 {{
                Some({name}_dbl4_add(t, *qt.at(b - 1))?)
            }} else {{
                Some({name}_dbl4_add2(t, *gt.at(a - 1), *qt.at(b - 1))?)
            }},
        }};
        i += 1;
    }}
    acc
}}
''')

src = f'''// BEGIN ecdsa: generated by scripts/ecdsa/gen.py; do not edit by hand.
/// u1 G + u2 Q on secp256k1 and secp256r1 for ecrecover (0x01) and
/// P256VERIFY (0x100), on Cairo's AddMod/MulMod builtins: Straus' method
/// with 4-bit windows (64 windows of four doublings and up to two
/// additions, each window one circuit), G's multiples tabled as constants.
/// Affine formulas; every circuit is fallible (an inverse of zero gives
/// None) and an exceptional step sends the caller to the exact syscall
/// path, so results match the EVM exactly. One Secp256k1Mul syscall costs
/// about 76k steps (Secp256r1Mul 125k), which is what this replaces.
pub(crate) mod ecdsa {{
use core::circuit::{{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_add, circuit_inverse, circuit_mul, circuit_sub, u384,
}};

/// An affine point.
#[derive(Copy, Drop, PartialEq)]
pub(crate) struct Pt {{
    pub x: u384,
    pub y: u384,
}}

/// The base-16 digits of s, most significant first.
fn nibbles(s: u256) -> Span<u8> {{
    let mut rev: Array<u8> = array![];
    let mut w = s.low;
    let mut k: u32 = 0;
    while k < 64 {{
        if k == 32 {{
            w = s.high;
        }}
        let (q, r) = DivRem::div_rem(w, 16);
        rev.append(r.try_into().unwrap());
        w = q;
        k += 1;
    }}
    let mut out: Array<u8> = array![];
    let mut k: u32 = 64;
    while k > 0 {{
        k -= 1;
        out.append(*rev.at(k));
    }}
    out.span()
}}

{chr(10).join(tables)}
{chr(10).join(fns)}
}}
// END ecdsa
'''
path = sys.argv[1]
text = open(path).read()
a = text.index("// BEGIN ecdsa")
b = text.index("// END ecdsa\n") + len("// END ecdsa\n")
open(path, 'w').write(text[:a] + src + text[b:])
print("written", len(src.splitlines()), "lines")
