"""Generate runtime/rt/pairing.cairo: the bn254 pairing check (precompile
0x08) on Cairo's modular-arithmetic builtins, from the reference in ref.py
(checked against py_ecc). Circuits come from the shared engine
(scripts/circuits.py).

    uv run --with py_ecc scripts/pairing/ref.py        # self-checks
    uv run --with py_ecc scripts/pairing/gen.py runtime/rt/pairing.cairo
    uv run --with py_ecc scripts/pairing/vectors.py examples/Pairing.scenario
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from circuits import (ONE, Circ, Tower, add, emit, f12_expr, f12_in, flat12, flat_g2, g2_expr, g2_in, mul, neg, prelude, sub)
from circuits import inv as circuit_inv
from ref import ATE, B2, G12, G13, GAMMA, P, R, X, XI

T = Tower(XI, GAMMA)
fns = []


def circuit(name, sig, build_outs, build_expr, fallible=False):
    c = Circ(name, P)
    fns.append(emit(c, sig, build_outs(c), build_expr, fallible))


def naf(n):
    """Non-adjacent form of n, most significant digit first."""
    d = []
    while n:
        z = 2 - n % 4 if n % 2 else 0
        n = (n - z) // 2
        d.append(z)
    return d[::-1]


def segments(digits):
    """Runs of doublings, each ending in a nonzero digit (the last run may
    end in none): [(k, digit)] after the leading digit."""
    segs, k = [], 0
    for z in digits[1:]:
        k += 1
        if z:
            segs.append((k, z))
            k = 0
    if k:
        segs.append((k, 0))
    return segs


def window3(n):
    """Sliding windows of width 3: the leading odd digit, then [(k, d)]: k
    squarings, then a multiplication by f^d (d odd, below 8)."""
    b = bin(n)[2:]
    i, seq, k = 0, [], 0
    while i < len(b):
        if b[i] == '0':
            k += 1
            i += 1
            continue
        j = min(i + 3, len(b))
        while b[j - 1] == '0':
            j -= 1
        seq.append((k + j - i, int(b[i:j], 2)))
        k, i = 0, j
    return seq[0][1], seq[1:], k


circuit("mul12", "f: F12, g: F12) -> F12", lambda c: flat12(T.mul12(c, f12_in(c, "f"), f12_in(c, "g"))), f12_expr(0))
circuit("frob12", "f: F12) -> F12", lambda c: flat12(T.frob12(c, f12_in(c, "f"))), f12_expr(0))
circuit("conj12", "f: F12) -> F12", lambda c: flat12(T.conj12(c, f12_in(c, "f"))), f12_expr(0))
circuit("easy", "f: F12) -> F12", lambda c: flat12(T.easy(c, f12_in(c, "f"))), f12_expr(0))


def mul_line(c, f, l, t, pa, pb):
    """f times the D-type line yp - l xp w + (l x_T - y_T) w^3 divided by yp
    (an Fp factor, killed by the final exponentiation): with pa = 1/yp and
    pb = -xp/yp, 1 + (l pb) w + (l x_T - y_T) pa w^3."""
    return T.mul_sparse(c, f, [(0, ONE), (1, T.scl(c, l, pb)), (3, T.scl(c, T.sub(c, T.mul(c, l, t[0]), t[1]), pa))])


def miller_dbl(sq):
    def build(c):
        f = f12_in(c, "f"); t = g2_in(c, "t"); pa = c.inp("pa"); pb = c.inp("pb")
        if sq:
            f = T.sq12(c, f)
        l, t2 = T.tangent(c, t)
        return flat12(mul_line(c, f, l, t, pa, pb)) + flat_g2(t2)
    return build


def miller_add(c):
    f = f12_in(c, "f"); t = g2_in(c, "t"); q = g2_in(c, "q"); pa = c.inp("pa"); pb = c.inp("pb")
    l, t2 = T.chord(c, t, q)
    return flat12(mul_line(c, f, l, t, pa, pb)) + flat_g2(t2)


def miller_prep(c):
    x = c.inp("xp"); y = c.inp("yp")
    a = circuit_inv(c, y)
    return [a, neg(c, mul(c, x, a))]


def cyc(k):
    def build(c):
        f = f12_in(c, "f")
        for _ in range(k):
            f = T.cyc_sq(c, f)
        return flat12(f)
    return build


XLEAD, XWIN, XTAIL = window3(X)
assert XTAIL == 0


def _unwindow(lead, win):
    v = lead
    for k, d in win:
        v = (v << k) + d
    return v


assert _unwindow(XLEAD, XWIN) == X and all(d % 2 and d < 8 for _, d in XWIN)
for k in (1, 4):
    circuit(f"cyc{k}", "f: F12) -> F12", cyc(k), f12_expr(0))


def frob_g2(c, q):
    return (T.mul(c, T.conj(c, q[0]), T.const(c, G12)), T.mul(c, T.conj(c, q[1]), T.const(c, G13)))


# [x]q along x's bits: runs of doublings, each ending in an addition of q
# (strict: None on an exceptional step).
XSEGS = segments([int(b) for b in bin(X)[2:]])
XKS = sorted({k for k, _ in XSEGS})


def g2_steps(k, add_q):
    def build(c):
        t = g2_in(c, "t")
        for _ in range(k):
            t = T.tangent(c, t)[1]
        if add_q:
            t = T.chord(c, t, g2_in(c, "q"))[1]
        return flat_g2(t)
    return build


assert all(z for _, z in XSEGS) and max(XKS) <= 5
circuit("g2_d0a", "t: G2, q: G2) -> G2", g2_steps(0, True), g2_expr(0), fallible=True)
circuit("g2_d1", "t: G2) -> G2", g2_steps(1, False), g2_expr(0), fallible=True)
for k in (1, 2, 3, 4):
    circuit(f"g2_d{k}a", "t: G2, q: G2) -> G2", g2_steps(k, True), g2_expr(0), fallible=True)


def g2_check(c):
    """With t = [x]q: [x + 1]q + psi([x]q) + psi^2([x]q) - psi^3([2x]q),
    as the difference of the two sides' coordinates. Strict steps."""
    q = g2_in(c, "q"); t = g2_in(c, "t")
    p1 = frob_g2(c, t)
    p2 = frob_g2(c, p1)
    lhs = T.chord(c, T.chord(c, T.chord(c, t, q)[1], p1)[1], p2)[1]
    rhs = frob_g2(c, frob_g2(c, frob_g2(c, T.tangent(c, t)[1])))
    return list(T.sub(c, lhs[0], rhs[0])) + list(T.sub(c, lhs[1], rhs[1]))


def frob_pts(c):
    """pi(q) and -pi^2(q) on the twist."""
    q = g2_in(c, "q")
    def frob(q): return (T.mul(c, T.conj(c, q[0]), T.const(c, GAMMA[2])), T.mul(c, T.conj(c, q[1]), T.const(c, GAMMA[3])))
    q1 = frob(q)
    q2 = frob(q1)
    return flat_g2(q1) + flat_g2((q2[0], T.neg(c, q2[1])))


def g1_curve(c):
    x = c.inp("x"); y = c.inp("y")
    return [sub(c, sub(c, mul(c, y, y), mul(c, mul(c, x, x), x)), c.const(3))]


def g2_curve(c):
    x, y = g2_in(c, "q")
    d = T.sub(c, T.sub(c, T.sq(c, y), T.mul(c, T.sq(c, x), x)), T.const(c, B2))
    return [d[0], d[1]]


circuit("miller_dbl_sq", "f: F12, t: G2, pa: u384, pb: u384) -> (F12, G2)", miller_dbl(True), f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_dbl", "f: F12, t: G2, pa: u384, pb: u384) -> (F12, G2)", miller_dbl(False), f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_add", "f: F12, t: G2, q: G2, pa: u384, pb: u384) -> (F12, G2)", miller_add, f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_prep", "xp: u384, yp: u384) -> (u384, u384)", miller_prep, "(@0@, @1@)")
circuit("g2_check", "q: G2, t: G2) -> (F2, F2)", g2_check, "(F2 { a: @0@, b: @1@ }, F2 { a: @2@, b: @3@ })", fallible=True)
circuit("frob_pts", "q: G2) -> (G2, G2)", frob_pts, f"({g2_expr(0)}, {g2_expr(4)})")
circuit("g1_curve", "x: u384, y: u384) -> u384", g1_curve, "@0@")
circuit("f2_neg", "v: F2) -> F2", lambda c: list(T.neg(c, (c.inp("v.a"), c.inp("v.b")))), "F2 { a: @0@, b: @1@ }")
circuit("g2_curve", "q: G2) -> (u384, u384)", g2_curve, "(@0@, @1@)")


# G1 (ecMul): affine doubling and chord on y^2 = x^3 + 3.
def g1_tangent(c, t):
    x, y = t
    xx = mul(c, x, x)
    l = mul(c, add(c, add(c, xx, xx), xx), circuit_inv(c, add(c, y, y)))
    x3 = sub(c, sub(c, mul(c, l, l), x), x)
    return (x3, sub(c, mul(c, l, sub(c, x, x3)), y))


def g1_chord(c, t, q):
    l = mul(c, sub(c, q[1], t[1]), circuit_inv(c, sub(c, q[0], t[0])))
    x3 = sub(c, sub(c, mul(c, l, l), t[0]), q[0])
    return (x3, sub(c, mul(c, l, sub(c, t[0], x3)), t[1]))


def g1_steps(k, add_q):
    def build(c):
        t = (c.inp("tx"), c.inp("ty"))
        for _ in range(k):
            t = g1_tangent(c, t)
        if add_q:
            t = g1_chord(c, t, (c.inp("qx"), c.inp("qy")))
        return list(t)
    return build


circuit("g1_dbl", "tx: u384, ty: u384) -> (u384, u384)", g1_steps(1, False), "(@0@, @1@)")
circuit("g1_add", "tx: u384, ty: u384, qx: u384, qy: u384) -> (u384, u384)", g1_steps(0, True), "(@0@, @1@)")
circuit("g1_dbl4", "tx: u384, ty: u384) -> (u384, u384)", g1_steps(4, False), "(@0@, @1@)")
circuit("g1_dbl4_add", "tx: u384, ty: u384, qx: u384, qy: u384) -> (u384, u384)", g1_steps(4, True), "(@0@, @1@)")

XSEGS_LIT = ", ".join(str(k) for k, _ in XSEGS)


XWIN_LIT = ", ".join(f"({k}, {d // 2})" for k, d in XWIN)


ATE_NAF = naf(ATE)
assert sum(z << i for i, z in enumerate(reversed(ATE_NAF))) == ATE and ATE_NAF[0] == 1
assert all(ATE_NAF[i] == 0 or ATE_NAF[i + 1] == 0 for i in range(len(ATE_NAF) - 1))
src = f'''//! alt_bn128 pairing check: precompile 0x08 (EIP-197).
//!
//! Input: k pairs of (G1 point, G2 point), 192 bytes each: x, y of the G1
//! point, then the G2 point as (x_im, x_re, y_im, y_re). Output: 32 bytes,
//! 1 if the product of the pairings is 1, else 0. Fails (None) when the
//! length is not a multiple of 192, a coordinate is not below P, a point is
//! not on its curve, or a G2 point is not in the order-r subgroup.
//!
//! Optimal ate pairing over Fp12 = Fp2[w]/(w^6 - xi), xi = 9 + u, with the
//! twist y^2 = x^3 + 3/xi (D-type, untwisted by (x w^2, y w^3)). One affine
//! Miller loop for all pairs (f squared once per step) over the NAF of
//! 6x + 2, with the two Frobenius lines; each line is divided by y_P (an Fp
//! factor the final exponentiation kills), so one coefficient is 1. Then the
//! final exponentiation (p^12 - 1)/r: easy part, then Scott et al.'s chain
//! for the hard part with Granger-Scott cyclotomic squarings and width-3
//! windows for f^x. G2 membership by El Housni, Guillevic and Piellard's
//! endomorphism test instead of a multiplication by r. The field arithmetic
//! runs on Cairo's AddMod/MulMod builtins: each heavy step (a Miller
//! iteration, an Fp12 product, ...) is one circuit. ecMul (rt::bn254) uses
//! the G1 circuits here (g1_smul). Generated by a script from a Python
//! reference checked against py_ecc (bilinearity, the exact final exponent,
//! non-degeneracy, G2 membership on points of every small order), and
//! tested against revm (examples/Pairing.scenario, examples/Crypto.scenario).
//! Do not edit by hand: regenerate with scripts/pairing/gen.py.

{prelude(P)}
use super::bytes::{{self, Bytes}};

const P: u256 = {hex(P)};
const R: u256 = {hex(R)};

{chr(10).join(fns)}

/// [x]q by the chain of x's bits; None on an exceptional step (a doubling
/// of y = 0 or an addition of +-q), which needs k q = O for some
/// 0 < k < 2^65: never for q of order r.
fn g2_xmul(q: G2) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let mut t = q;
    for k in x_runs() {{
        let mut k = *k;
        while k > 4 {{
            t = g2_d1(t)?;
            k -= 1;
        }}
        t = if k == 4 {{
            g2_d4a(t, q)?
        }} else if k == 3 {{
            g2_d3a(t, q)?
        }} else if k == 2 {{
            g2_d2a(t, q)?
        }} else {{
            g2_d1a(t, q)?
        }};
    }}
    Some(t)
}}

/// x's bits after the leading one as runs of k doublings, each followed by
/// an addition of the base.
fn x_runs() -> Span<u32> {{
    array![{XSEGS_LIT}].span()
}}

/// q (on the twist, not infinity) is in G2: [x + 1]q + psi([x]q) +
/// psi^2([x]q) = psi^3([2x]q) (El Housni, Guillevic, Piellard, "Co-factor
/// clearing and subgroup membership testing on pairing-friendly curves",
/// 2022; checked on points of every small order of the twist in
/// scripts/pairing/ref.py). For q in G2 no step is exceptional (the
/// multiples met are fixed distinct nonzero residues mod r), so an
/// exceptional step means q is not in G2.
#[inline(never)]
fn in_subgroup(q: G2) -> bool {{
    core::internal::revoke_ap_tracking();
    let t = match g2_xmul(q) {{
        Some(t) => t,
        None => {{ return false; }},
    }};
    match g2_check(q, t) {{
        Some((a, b)) => a == f2_zero() && b == f2_zero(),
        None => false,
    }}
}}

/// p + q on the twist (None is the point at infinity): the chord, the
/// tangent for p = q, infinity for p = -q.
fn g2_add(p: Option<G2>, q: Option<G2>) -> Option<G2> {{
    let p = match p {{
        Some(p) => p,
        None => {{ return q; }},
    }};
    let q = match q {{
        Some(q) => q,
        None => {{ return Some(p); }},
    }};
    if p.x == q.x {{
        if p.y == q.y && p.y != f2_zero() {{
            return g2_d1(p);
        }}
        return None;
    }}
    g2_d0a(p, q)
}}

/// s q, double-and-add from the top set bit of s.
#[inline(never)]
fn g2_mul(q: Option<G2>, s: u256) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G2> = None;
    let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
    while bit != 0 && s & bit == 0 {{
        bit /= 2;
    }}
    while bit != 0 {{
        acc = g2_add(acc, acc);
        if s & bit != 0 {{
            acc = g2_add(acc, q);
        }}
        bit /= 2;
    }}
    acc
}}

/// q (on the twist) is in G2 by the definition: [r]q = O (g2_mul over the
/// bits of r). The check of the proved mode (hyperdrive.toml
/// `[precompiles] proved_g2`; G2Subgroup.lean `inSubgroupR_iff`).
fn in_subgroup_r(q: G2) -> bool {{
    match g2_mul(Some(q), R) {{
        Some(_) => false,
        None => true,
    }}
}}

/// NAF digits of 6x + 2 after the leading one (2 for -1).
fn ate_naf() -> Span<u8> {{
    array![{", ".join(str(z % 3) for z in ATE_NAF[1:])}].span()
}}

/// The Miller loop of every pair (q, -q, miller_prep(P)) at once, f squared
/// once per step, over the NAF of 6x + 2, then the two Frobenius lines. For
/// q of order r the loop never meets t = +-q, so every line is a proper
/// chord or tangent.
#[inline(never)]
fn miller(pairs: Span<(G2, G2, u384, u384)>) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut ts: Array<G2> = array![];
    for pr in pairs {{
        let (q, _, _, _) = *pr;
        ts.append(q);
    }}
    for digit in ate_naf() {{
        let mut next: Array<G2> = array![];
        let mut i = 0;
        for pr in pairs {{
            let (_, _, pa, pb) = *pr;
            let (f2, t2) = if i == 0 {{ miller_dbl_sq(f, *ts.at(i), pa, pb) }} else {{ miller_dbl(f, *ts.at(i), pa, pb) }};
            f = f2;
            next.append(t2);
            i += 1;
        }}
        ts = next;
        if *digit != 0 {{
            let mut next: Array<G2> = array![];
            let mut i = 0;
            for pr in pairs {{
                let (q, nq, pa, pb) = *pr;
                let (f3, t3) = miller_add(f, *ts.at(i), if *digit == 1 {{ q }} else {{ nq }}, pa, pb);
                f = f3;
                next.append(t3);
                i += 1;
            }}
            ts = next;
        }}
    }}
    let mut i = 0;
    for pr in pairs {{
        let (q, _, pa, pb) = *pr;
        let (q1, q2) = frob_pts(q);
        let (f2, t) = miller_add(f, *ts.at(i), q1, pa, pb);
        let (f3, _) = miller_add(f2, t, q2, pa, pb);
        f = f3;
        i += 1;
    }}
    f
}}

/// Sliding windows of width 3 over x's bits after the leading window
/// (f^{XLEAD}): (k, i): k squarings, then a multiplication by f^(2 i + 1).
fn x_windows() -> Span<(u32, u32)> {{
    array![{XWIN_LIT}].span()
}}

/// f^x for f in the cyclotomic subgroup: cyclotomic squarings and sliding
/// windows of width 3 over x's bits (table f, f^3, f^5, f^7).
#[inline(never)]
fn exp_x(f: F12) -> F12 {{
    core::internal::revoke_ap_tracking();
    let f2 = cyc1(f);
    let f3 = mul12(f, f2);
    let f5 = mul12(f3, f2);
    let table = array![f, f3, f5, mul12(f5, f2)];
    let mut r = *table.at({XLEAD // 2});
    for w in x_windows() {{
        let (mut k, i) = *w;
        while k >= 4 {{
            r = cyc4(r);
            k -= 4;
        }}
        while k > 0 {{
            r = cyc1(r);
            k -= 1;
        }}
        r = mul12(r, *table.at(i));
    }}
    r
}}

#[inline(never)]
fn final_exp(f: F12) -> F12 {{
    core::internal::revoke_ap_tracking();
    let f = easy(f);
    // Hard part, (p^4 - p^2 + 1)/r; conj12 is the inverse from here on.
    let fx = exp_x(f);
    let fx2 = exp_x(fx);
    let fx3 = exp_x(fx2);
    let fp = frob12(f);
    let fp2 = frob12(fp);
    let fp3 = frob12(fp2);
    let y0 = mul12(mul12(fp, fp2), fp3);
    let y1 = conj12(f);
    let y2 = frob12(frob12(fx2));
    let y3 = conj12(frob12(fx));
    let y4 = conj12(mul12(fx, frob12(fx2)));
    let y5 = conj12(fx2);
    let y6 = conj12(mul12(fx3, frob12(fx3)));
    let t0 = mul12(mul12(cyc1(y6), y4), y5);
    let t1 = mul12(mul12(y3, y5), t0);
    let t0 = mul12(t0, y2);
    let t1 = cyc1(mul12(cyc1(t1), t0));
    let t0 = mul12(t1, y1);
    let t1 = mul12(t1, y0);
    mul12(cyc1(t0), t1)
}}

fn word(input: @Bytes, k: u32) -> u256 {{
    bytes::load(input, (32 * k).into())
}}

/// The base-16 digits of s, most significant first.
fn nibbles(s: u256) -> Array<u8> {{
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
    out
}}

/// s (x, y) for a point (x, y) on the curve other than infinity (so of
/// order r: the cofactor is 1). s mod r in 4-bit fixed windows over the
/// table j (x, y), j < 16. No step is exceptional: before each doubling the
/// accumulator is k (x, y) with 0 < k and 16 k below r, and each addition
/// adds d (x, y), 0 < d < 16, to 16 k (x, y) with 0 < 16 k + d < r, so the
/// two points are distinct and not opposite.
pub(crate) fn g1_smul(x: u256, y: u256, s: u256) -> (u256, u256) {{
    core::internal::revoke_ap_tracking();
    let s = s % {hex(R)};
    if s == 0 {{
        return (0, 0);
    }}
    let p: (u384, u384) = (x.into(), y.into());
    let mut table: Array<(u384, u384)> = array![p, p, g1_dbl(x.into(), y.into())];
    let mut j: u32 = 3;
    while j < 16 {{
        let (tx, ty) = *table.at(j - 1);
        table.append(g1_add(tx, ty, x.into(), y.into()));
        j += 1;
    }}
    let mut acc: Option<(u384, u384)> = None;
    for d in nibbles(s) {{
        let d: u32 = d.into();
        acc = match acc {{
            None => if d == 0 {{ None }} else {{ Some(*table.at(d)) }},
            Some((tx, ty)) => if d == 0 {{
                Some(g1_dbl4(tx, ty))
            }} else {{
                let (qx, qy) = *table.at(d);
                Some(g1_dbl4_add(tx, ty, qx, qy))
            }},
        }};
    }}
    let (rx, ry) = acc.unwrap();
    (rx.try_into().unwrap(), ry.try_into().unwrap())
}}

/// ecPairing: None for malformed input (the call then fails). G2 points
/// are checked with in_subgroup_r if proved, else in_subgroup.
pub fn pairing(input: @Bytes, proved: bool) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len % 192 != 0 {{
        return None;
    }}
    let mut pairs: Array<(G2, G2, u384, u384)> = array![];
    let mut k = 0;
    while k < len / 192 {{
        let w = 6 * k;
        k += 1;
        let (x1, y1) = (word(input, w), word(input, w + 1));
        let (x2b, x2a) = (word(input, w + 2), word(input, w + 3));
        let (y2b, y2a) = (word(input, w + 4), word(input, w + 5));
        if x1 >= P || y1 >= P || x2a >= P || x2b >= P || y2a >= P || y2b >= P {{
            return None;
        }}
        let xp: u384 = x1.into();
        let yp: u384 = y1.into();
        let q = mk_g2(F2 {{ a: x2a.into(), b: x2b.into() }}, F2 {{ a: y2a.into(), b: y2b.into() }});
        let p_inf = x1 == 0 && y1 == 0;
        if !p_inf && g1_curve(xp, yp) != zero() {{
            return None;
        }}
        let q_inf = x2a == 0 && x2b == 0 && y2a == 0 && y2b == 0;
        if !q_inf {{
            if g2_curve(q) != (zero(), zero()) {{
                return None;
            }}
            if !(if proved {{ in_subgroup_r(q) }} else {{ in_subgroup(q) }}) {{
                return None;
            }}
        }}
        if p_inf || q_inf {{
            continue;
        }}
        let (pa, pb) = miller_prep(xp, yp);
        pairs.append((q, mk_g2(q.x, f2_neg(q.y)), pa, pb));
    }}
    let one = pairs.len() == 0 || final_exp(miller(pairs.span())).unbox() == f12_one().unbox();
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, if one {{ 1 }} else {{ 0 }});
    Some(bytes::finish(b))
}}
'''
open(sys.argv[1], 'w').write(src)
print("written", len(src.splitlines()), "lines")
