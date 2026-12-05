"""Generate runtime/rt/bls.cairo: the EIP-2537 bls12-381 precompiles on
Cairo's modular-arithmetic builtins, from the reference in ref.py.

    uv run --with py_ecc scripts/bls/gen.py runtime/rt/bls.cairo
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from circuits import (Circ, Tower, emit, f12_expr, f12_in, flat12, flat_g2, fp_chord, fp_tangent, g1_expr, g1_in,
                      g2_expr, g2_in, mul, neg, prelude, sub)
from ref import B2, GAMMA, H_EFF_G1, ISO1, ISO2, P, PSI_X, PSI_Y, R, TAU_G2, XA, XI, g1 as to_g1, g2 as to_g2, inv2, mul2
import py_ecc.bls12_381 as PB
from circuits import add, limbs

T = Tower(XI, GAMMA)
fns = []


def circuit(name, sig, build_outs, build_expr):
    c = Circ(name, P)
    outs = build_outs(c)
    fns.append(emit(c, sig, outs, build_expr))


circuit("mul12", "f: F12, g: F12) -> F12", lambda c: flat12(T.mul12(c, f12_in(c, "f"), f12_in(c, "g"))), f12_expr(0))
circuit("sq12", "f: F12) -> F12", lambda c: flat12(T.sq12(c, f12_in(c, "f"))), f12_expr(0))
circuit("frob12", "f: F12) -> F12", lambda c: flat12(T.frob12(c, f12_in(c, "f"))), f12_expr(0))
circuit("conj12", "f: F12) -> F12", lambda c: flat12(T.conj12(c, f12_in(c, "f"))), f12_expr(0))
circuit("easy", "f: F12) -> F12", lambda c: flat12(T.easy(c, f12_in(c, "f"))), f12_expr(0))


def line(c, l, t, xp, yp):
    """M-type twist, scaled by w^3: (l x_T - y_T) + (-l x_P) w^2 + y_P w^3."""
    return [T.sub(c, T.mul(c, l, t[0]), t[1]), None, T.neg(c, T.scl(c, l, xp)), (yp, c.const(0)), None, None]


def miller_dbl(c):
    f = f12_in(c, "f"); t = g2_in(c, "t"); xp = c.inp("p.x"); yp = c.inp("p.y")
    l, t2 = T.tangent(c, t)
    return flat12(T.mul12(c, T.sq12(c, f), line(c, l, t, xp, yp))) + flat_g2(t2)


def miller_add(c):
    f = f12_in(c, "f"); t = g2_in(c, "t"); q = g2_in(c, "q"); xp = c.inp("p.x"); yp = c.inp("p.y")
    l, t2 = T.chord(c, t, q)
    return flat12(T.mul12(c, f, line(c, l, t, xp, yp))) + flat_g2(t2)


circuit("miller_dbl", "f: F12, t: G2, p: G1) -> (F12, G2)", miller_dbl, f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_add", "f: F12, t: G2, q: G2, p: G1) -> (F12, G2)", miller_add, f"({f12_expr(0)}, {g2_expr(12)})")
circuit("g2_dbl", "t: G2) -> G2", lambda c: flat_g2(T.tangent(c, g2_in(c, "t"))[1]), g2_expr(0))
circuit("g2_add_distinct", "t: G2, q: G2) -> G2", lambda c: flat_g2(T.chord(c, g2_in(c, "t"), g2_in(c, "q"))[1]), g2_expr(0))
circuit("g1_dbl", "t: G1) -> G1", lambda c: list(fp_tangent(c, g1_in(c, "t"))), g1_expr(0))
circuit("g1_add_distinct", "t: G1, q: G1) -> G1", lambda c: list(fp_chord(c, g1_in(c, "t"), g1_in(c, "q"))), g1_expr(0))


def g1_curve(c):
    x, y = g1_in(c, "p")
    return [sub(c, sub(c, mul(c, y, y), mul(c, mul(c, x, x), x)), c.const(4))]


def g2_curve(c):
    x, y = g2_in(c, "q")
    d = T.sub(c, T.sub(c, T.sq(c, y), T.mul(c, T.sq(c, x), x)), T.const(c, B2))
    return [d[0], d[1]]


circuit("g1_curve", "p: G1) -> u384", g1_curve, "@0@")
circuit("g2_curve", "q: G2) -> F2", g2_curve, "F2 { a: @0@, b: @1@ }")


def decompress(c):
    """y = (x^3 + 4)^((p + 1)/4) (a square root when one exists, p = 3 mod 4),
    and y^2 - (x^3 + 4), zero exactly when it is one."""
    x = c.inp("x")
    v = add(c, mul(c, mul(c, x, x), x), c.const(4))
    r = v
    for bit in bin((P + 1) // 4)[3:]:
        r = mul(c, r, r)
        if bit == '1':
            r = mul(c, r, v)
    return [r, sub(c, mul(c, r, r), v)]


circuit("decompress", "x: u384) -> (u384, u384)", decompress, "(@0@, @1@)")
circuit("fp_neg", "v: u384) -> u384", lambda c: [neg(c, c.inp("v"))], "@0@")
circuit("f2_neg", "v: F2) -> F2", lambda c: list(T.neg(c, (c.inp("v.a"), c.inp("v.b")))), "F2 { a: @0@, b: @1@ }")


# ---- map to curve: simplified SWU, isogeny, cofactor (scripts/bls/ref.py)
class SFp:
    """Symbolic Fp with the same interface as SFp2."""
    def __init__(s, c): s.c = c
    def inp(s, v): return s.c.inp(v)
    def const(s, v): return s.c.const(v)
    def add(s, a, b): return add(s.c, a, b)
    def sub(s, a, b): return sub(s.c, a, b)
    def mul(s, a, b): return mul(s.c, a, b)
    def inv(s, a): return circuit_inv(s.c, a)
    def neg(s, a): return neg(s.c, a)
    def flat(s, a): return [a]


class SFp2:
    def __init__(s, c): s.c = c
    def inp(s, v): return (s.c.inp(f"{v}.a"), s.c.inp(f"{v}.b"))
    def const(s, v): return T.const(s.c, v)
    def add(s, a, b): return T.add(s.c, a, b)
    def sub(s, a, b): return T.sub(s.c, a, b)
    def mul(s, a, b): return T.mul(s.c, a, b)
    def inv(s, a): return T.inv(s.c, a)
    def neg(s, a): return T.neg(s.c, a)
    def flat(s, a): return list(a)


from circuits import inv as circuit_inv


def swu_circuits(tag, S, iso, ty, lit, pexpr, ptype):
    A, Bc, Z = iso["A"], iso["B"], iso["Z"]
    sig_out = {"u384": "@0@", "F2": "F2 { a: @0@, b: @1@ }"}[ty]
    def out(i):
        return "@%d@" % i if ty == "u384" else "F2 { a: @%d@, b: @%d@ }" % (2 * i, 2 * i + 1)
    def den(c):
        F = S(c); u = F.inp("u")
        zu2 = F.mul(F.const(Z), F.mul(u, u))
        return F.flat(F.add(F.mul(zu2, zu2), zu2))
    def x1(c):
        F = S(c); d = F.inp("d")
        return F.flat(F.mul(F.neg(F.mul(F.const(Bc), F.inv(F.const(A)))), F.add(F.const(ONE[ty]), F.inv(d))))
    def gs(c):
        F = S(c); x1 = F.inp("x1"); u = F.inp("u")
        def g(x): return F.add(F.mul(F.add(F.mul(x, x), F.const(A)), x), F.const(Bc))
        x2 = F.mul(F.mul(F.const(Z), F.mul(u, u)), x1)
        return F.flat(g(x1)) + F.flat(x2) + F.flat(g(x2))
    def ev(F, ks, x):
        acc = F.const(ks[-1])
        for k in reversed(ks[:-1]):
            acc = F.add(F.mul(acc, x), F.const(k))
        return acc
    def iso_den(c):
        F = S(c); x = F.inp("x")
        return F.flat(ev(F, iso["K"][1], x)) + F.flat(ev(F, iso["K"][3], x))
    def iso_map(c):
        F = S(c); x = F.inp("p.x"); y = F.inp("p.y")
        xn, xd, yn, yd = (ev(F, ks, x) for ks in iso["K"])
        return F.flat(F.mul(xn, F.inv(xd))) + F.flat(F.mul(y, F.mul(yn, F.inv(yd))))
    circuit(f"swu{tag}_den", f"u: {ty}) -> {ty}", den, sig_out)
    circuit(f"swu{tag}_x1", f"d: {ty}) -> {ty}", x1, sig_out)
    circuit(f"swu{tag}_g", f"x1: {ty}, u: {ty}) -> ({ty}, {ty}, {ty})", gs, f"({out(0)}, {out(1)}, {out(2)})")
    circuit(f"iso{tag}_den", f"x: {ty}) -> ({ty}, {ty})", iso_den, f"({out(0)}, {out(1)})")
    circuit(f"iso{tag}", f"p: {ptype}) -> {ptype}", iso_map, pexpr)


ONE = {"u384": 1, "F2": (1, 0)}
swu_circuits("1", SFp, ISO1, "u384", None, g1_expr(0), "G1")
swu_circuits("2", SFp2, ISO2, "F2", None, g2_expr(0), "G2")


def fp_sqrt(c):
    """r = v^((p + 1)/4) and r^2 - v: r is a square root of v iff that is 0."""
    v = c.inp("v")
    r = v
    for bit in bin((P + 1) // 4)[3:]:
        r = mul(c, r, r)
        if bit == '1':
            r = mul(c, r, v)
    return [r, sub(c, mul(c, r, r), v)]


circuit("fp_sqrt", "v: u384) -> (u384, u384)", fp_sqrt, "(@0@, @1@)")
circuit("f2_norm", "v: F2) -> u384", lambda c: [add(c, mul(c, c.inp("v.a"), c.inp("v.a")), mul(c, c.inp("v.b"), c.inp("v.b")))], "@0@")
circuit("half_sum", "a: u384, s: u384) -> u384", lambda c: [mul(c, add(c, c.inp("a"), c.inp("s")), c.const(pow(2, P - 2, P)))], "@0@")
circuit("f2_im", "b: u384, x0: u384) -> u384", lambda c: [mul(c, c.inp("b"), circuit_inv(c, add(c, c.inp("x0"), c.inp("x0"))))], "@0@")


def psi_c(c):
    x, y = g2_in(c, "q")
    return flat_g2((T.mul(c, T.conj(c, x), T.const(c, PSI_X)), T.mul(c, T.conj(c, y), T.const(c, PSI_Y))))


circuit("psi", "q: G2) -> G2", psi_c, g2_expr(0))


def fp_div(a, b): return a * pow(b, P - 2, P) % P
SWU1_X0 = fp_div(ISO1["B"], ISO1["Z"] * ISO1["A"])
SWU2_X0 = mul2(ISO2["B"], inv2(mul2(ISO2["Z"], ISO2["A"])))


def u384_lit(v):
    l = limbs(v)
    return f"u384 {{ limb0: {l[0]:#x}, limb1: {l[1]:#x}, limb2: {l[2]:#x}, limb3: {l[3]:#x} }}"


def g1_lit(p): return f"G1 {{ x: {u384_lit(p[0])}, y: {u384_lit(p[1])} }}"
def g2_lit(q):
    return (f"G2 {{ x: F2 {{ a: {u384_lit(q[0][0])}, b: {u384_lit(q[0][1])} }}, "
            f"y: F2 {{ a: {u384_lit(q[1][0])}, b: {u384_lit(q[1][1])} }} }}")


G1_GEN, G2_GEN = to_g1(PB.G1), to_g2(PB.G2)
HALF = (P - 1) // 2


src = f'''//! bls12-381 precompiles: 0x0a KZG point evaluation (EIP-4844), and the
//! EIP-2537 operations 0x0b G1ADD, 0x0c G1MSM, 0x0d G2ADD, 0x0e G2MSM,
//! 0x0f PAIRING_CHECK, 0x10 MAP_FP_TO_G1, 0x11 MAP_FP2_TO_G2.
//!
//! Encodings: a field element is 64 bytes big-endian whose top 16 bytes are
//! zero and whose value is below p; G1 points are (x, y), G2 points are
//! (x.c0, x.c1, y.c0, y.c1), all zero bytes is the point at infinity; scalars
//! are 32 bytes. Points must be on their curve; MSM and pairing inputs must
//! also be in the order-r subgroup. Malformed input fails the call (None).
//!
//! Fp12 = Fp2[w]/(w^6 - xi), xi = 1 + u; G2 on the M-type twist
//! y^2 = x^3 + 4 xi. The pairing check is the ate Miller loop over |x| with
//! lines scaled by w^3, then the final exponentiation with the hard part
//! raised to 3 (Hayashida et al.), which keeps the check "product == 1"
//! exact. Heavy steps are circuits on the AddMod/MulMod builtins. Generated
//! by scripts/bls/gen.py from scripts/bls/ref.py (checked against py_ecc);
//! tested against revm (examples/Bls.scenario). Do not edit by hand.

{prelude(P)}
use super::bytes::{{self, Bytes}};

const P_HI: u128 = {hex(P >> 256)};
const P_LO: u256 = {hex(P & ((1 << 256) - 1))};
const R: u256 = {hex(R)};

#[derive(Copy, Drop, PartialEq)]
struct G1 {{
    x: u384,
    y: u384,
}}

{chr(10).join(fns)}

// ---- encoding ---------------------------------------------------------------

const POW96: u256 = 0x1000000000000000000000000;
const POW64: u256 = 0x10000000000000000;
const POW32: u256 = 0x100000000;

fn limb(v: u256) -> felt252 {{
    v.try_into().unwrap()
}}

/// h * 2^256 + l as a u384 (h < 2^128).
fn to_u384(h: u128, l: u256) -> u384 {{
    let r = l / POW96;
    let h: u256 = h.into();
    u384 {{
        limb0: limb(l % POW96).try_into().unwrap(),
        limb1: limb(r % POW96).try_into().unwrap(),
        limb2: limb(r / POW96 + (h % POW32) * POW64).try_into().unwrap(),
        limb3: limb(h / POW32).try_into().unwrap(),
    }}
}}

/// (v / 2^256, v % 2^256).
fn from_u384(v: u384) -> (u128, u256) {{
    let l0: felt252 = v.limb0.into();
    let l1: felt252 = v.limb1.into();
    let l2: felt252 = v.limb2.into();
    let l3: felt252 = v.limb3.into();
    let (l0, l1, l2, l3): (u256, u256, u256, u256) = (l0.into(), l1.into(), l2.into(), l3.into());
    let lo = l0 + l1 * POW96 + (l2 % POW64) * POW96 * POW96;
    let hi = l2 / POW64 + l3 * POW32;
    (hi.try_into().unwrap(), lo)
}}

/// The field element at byte `off`: None unless its top 16 bytes are zero
/// and it is below p.
fn read_fp(input: @Bytes, off: u32) -> Option<u384> {{
    let hi = bytes::load(input, off.into());
    let lo = bytes::load(input, (off + 32).into());
    if hi.high != 0 || hi.low > P_HI || (hi.low == P_HI && lo >= P_LO) {{
        return None;
    }}
    Some(to_u384(hi.low, lo))
}}

fn push_fp(ref b: bytes::Builder, v: u384) {{
    let (hi, lo) = from_u384(v);
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, hi);
    bytes::push_chunk(ref b, lo.high);
    bytes::push_chunk(ref b, lo.low);
}}

/// A G1 point at `off`: None if malformed or off the curve; Some(None) for
/// the point at infinity.
fn read_g1(input: @Bytes, off: u32) -> Option<Option<G1>> {{
    let x = read_fp(input, off)?;
    let y = read_fp(input, off + 64)?;
    if x == zero() && y == zero() {{
        return Some(None);
    }}
    let p = G1 {{ x, y }};
    if g1_curve(p) != zero() {{
        return None;
    }}
    Some(Some(p))
}}

fn read_g2(input: @Bytes, off: u32) -> Option<Option<G2>> {{
    let xa = read_fp(input, off)?;
    let xb = read_fp(input, off + 64)?;
    let ya = read_fp(input, off + 128)?;
    let yb = read_fp(input, off + 192)?;
    let q = G2 {{ x: F2 {{ a: xa, b: xb }}, y: F2 {{ a: ya, b: yb }} }};
    if q.x == f2_zero() && q.y == f2_zero() {{
        return Some(None);
    }}
    if g2_curve(q) != f2_zero() {{
        return None;
    }}
    Some(Some(q))
}}

fn encode_g1(p: Option<G1>) -> Bytes {{
    let mut b = bytes::builder();
    match p {{
        Some(p) => {{
            push_fp(ref b, p.x);
            push_fp(ref b, p.y);
        }},
        None => {{
            push_fp(ref b, zero());
            push_fp(ref b, zero());
        }},
    }}
    bytes::finish(b)
}}

fn encode_g2(q: Option<G2>) -> Bytes {{
    let mut b = bytes::builder();
    let q = match q {{
        Some(q) => q,
        None => G2 {{ x: f2_zero(), y: f2_zero() }},
    }};
    push_fp(ref b, q.x.a);
    push_fp(ref b, q.x.b);
    push_fp(ref b, q.y.a);
    push_fp(ref b, q.y.b);
    bytes::finish(b)
}}

// ---- group operations -----------------------------------------------------

fn g1_add(p: Option<G1>, q: Option<G1>) -> Option<G1> {{
    let p = match p {{
        Some(p) => p,
        None => {{ return q; }},
    }};
    let q = match q {{
        Some(q) => q,
        None => {{ return Some(p); }},
    }};
    if p.x == q.x {{
        if p.y == q.y && p.y != zero() {{
            return Some(g1_dbl(p));
        }}
        return None;
    }}
    Some(g1_add_distinct(p, q))
}}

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
            return Some(g2_dbl(p));
        }}
        return None;
    }}
    Some(g2_add_distinct(p, q))
}}

/// s * p, double-and-add from the top set bit of s.
#[inline(never)]
fn g1_mul(p: Option<G1>, s: u256) -> Option<G1> {{
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G1> = None;
    let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
    while bit != 0 && s & bit == 0 {{
        bit /= 2;
    }}
    while bit != 0 {{
        acc = g1_add(acc, acc);
        if s & bit != 0 {{
            acc = g1_add(acc, p);
        }}
        bit /= 2;
    }}
    acc
}}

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

fn in_g1(p: Option<G1>) -> bool {{
    g1_mul(p, R).is_none()
}}

fn in_g2(q: Option<G2>) -> bool {{
    g2_mul(q, R).is_none()
}}

// ---- pairing ----------------------------------------------------------------

/// Bits of |x| after the leading one.
fn x_bits() -> Span<u8> {{
    array![{", ".join(bin(XA)[3:])}].span()
}}

/// Miller loop over |x| (no conjugation for x < 0: it inverts every factor
/// alike, so "product == 1" is unchanged). For q of order r the loop never
/// meets t = +-q.
#[inline(never)]
fn miller(q: G2, p: G1) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut t = q;
    for bit in x_bits() {{
        let (f2, t2) = miller_dbl(f, t, p);
        f = f2;
        t = t2;
        if *bit == 1 {{
            let (f3, t3) = miller_add(f, t, q, p);
            f = f3;
            t = t3;
        }}
    }}
    f
}}

/// f^x for f in the cyclotomic subgroup (x < 0: conj is the inverse there).
#[inline(never)]
fn exp_x(f: F12) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut r = f;
    for bit in x_bits() {{
        r = sq12(r);
        if *bit == 1 {{
            r = mul12(r, f);
        }}
    }}
    conj12(r)
}}

/// f^(3 (p^12 - 1)/r).
#[inline(never)]
fn final_exp(f: F12) -> F12 {{
    core::internal::revoke_ap_tracking();
    let f = easy(f);
    let fx = exp_x(f);
    let t3 = mul12(mul12(exp_x(fx), sq12(conj12(fx))), f);
    let t2 = exp_x(t3);
    let t1 = mul12(exp_x(t2), conj12(t3));
    let t0 = mul12(exp_x(t1), mul12(sq12(f), f));
    mul12(mul12(t0, frob12(t1)), mul12(frob12(frob12(t2)), frob12(frob12(frob12(t3)))))
}}

// ---- KZG point evaluation (EIP-4844) ---------------------------------------

fn g1_gen() -> G1 {{
    {g1_lit(G1_GEN)}
}}

fn g2_gen() -> G2 {{
    {g2_lit(G2_GEN)}
}}

/// [tau]G2 of the Ethereum KZG ceremony (g2_monomial_1 of trusted_setup_4096).
fn tau_g2() -> G2 {{
    {g2_lit(TAU_G2)}
}}

const HALF_HI: u128 = {hex(HALF >> 256)};
const HALF_LO: u256 = {hex(HALF & ((1 << 256) - 1))};
const POW125: u128 = 0x20000000000000000000000000000000;

fn g1_neg(p: Option<G1>) -> Option<G1> {{
    match p {{
        Some(p) => Some(G1 {{ x: p.x, y: fp_neg(p.y) }}),
        None => None,
    }}
}}

fn g2_neg(q: Option<G2>) -> Option<G2> {{
    match q {{
        Some(q) => Some(G2 {{ x: q.x, y: f2_neg(q.y) }}),
        None => None,
    }}
}}

/// A compressed G1 point (48 bytes, ZCash format) at `off`, in G1: the
/// top three bits are the compression, infinity and sign flags.
fn read_compressed(input: @Bytes, off: u32) -> Option<Option<G1>> {{
    let w0 = bytes::load(input, off.into());
    let w1 = bytes::load(input, (off + 32).into());
    let hi = w0.high;
    let lo = u256 {{ high: w0.low, low: w1.high }};
    let compressed = hi / (POW125 * 4) == 1;
    let infinity = (hi / (POW125 * 2)) % 2 == 1;
    let largest = (hi / POW125) % 2 == 1;
    if !compressed || (largest && infinity) {{
        return None;
    }}
    let xh = hi % POW125;
    if infinity {{
        return if xh == 0 && lo == 0 {{ Some(None) }} else {{ None }};
    }}
    if xh > P_HI || (xh == P_HI && lo >= P_LO) {{
        return None;
    }}
    let x = to_u384(xh, lo);
    let (y, check) = decompress(x);
    if check != zero() {{
        return None;
    }}
    let (yh, yl) = from_u384(y);
    let big = yh > HALF_HI || (yh == HALF_HI && yl > HALF_LO);
    let y = if big == largest {{ y }} else {{ fp_neg(y) }};
    let p = Some(G1 {{ x, y }});
    if !in_g1(p) {{
        return None;
    }}
    Some(p)
}}

/// 0x0a: KZG point evaluation. Input: versioned_hash, z, y (32 bytes each),
/// commitment, proof (48 bytes each, compressed G1). Checks the versioned
/// hash (0x01 ++ sha256(commitment)[1..]), z, y < r, and
/// e(C - [y]G1, -G2) e(proof, [tau - z]G2) == 1. Returns
/// FIELD_ELEMENTS_PER_BLOB (4096) and the BLS modulus r; None otherwise.
pub fn kzg(input: @Bytes) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    if input.len != 192 {{
        return None;
    }}
    let mut cb = bytes::builder();
    let mut i = 96;
    while i < 144 {{
        bytes::push(ref cb, bytes::byte_at(input, i));
        i += 1;
    }}
    let h = bytes::load(@super::precompile::sha256(@bytes::finish(cb)), 0);
    let mask: u256 = 0x00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
    let versioned: u256 = (h & mask) | 0x0100000000000000000000000000000000000000000000000000000000000000;
    if bytes::load(input, 0) != versioned {{
        return None;
    }}
    let z = bytes::load(input, 32);
    let y = bytes::load(input, 64);
    if z >= R || y >= R {{
        return None;
    }}
    let c = read_compressed(input, 96)?;
    let w = read_compressed(input, 144)?;
    let pmy = g1_add(c, g1_neg(g1_mul(Some(g1_gen()), y)));
    let xmz = g2_add(Some(tau_g2()), g2_neg(g2_mul(Some(g2_gen()), z)));
    let mut f = f12_one();
    let mut any = false;
    if let (Some(p), Some(q)) = (pmy, g2_neg(Some(g2_gen()))) {{
        f = mul12(f, miller(q, p));
        any = true;
    }}
    if let (Some(p), Some(q)) = (w, xmz) {{
        f = mul12(f, miller(q, p));
        any = true;
    }}
    if any && final_exp(f) != f12_one() {{
        return None;
    }}
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, 4096);
    bytes::push_chunk(ref b, R.high);
    bytes::push_chunk(ref b, R.low);
    Some(bytes::finish(b))
}}

// ---- map to curve (RFC 9380 simplified SWU) -------------------------------

fn sgn0(v: u384) -> bool {{
    let (_, lo) = from_u384(v);
    lo % 2 == 1
}}

fn sgn0_f2(v: F2) -> bool {{
    sgn0(v.a) || (v.a == zero() && sgn0(v.b))
}}

/// A square root of v in Fp2, if v is a square (any of the two).
fn f2_sqrt(v: F2) -> Option<F2> {{
    if v.b == zero() {{
        let (r, c) = fp_sqrt(v.a);
        if c == zero() {{
            return Some(F2 {{ a: r, b: zero() }});
        }}
        let (r, c) = fp_sqrt(fp_neg(v.a));
        if c == zero() {{
            return Some(F2 {{ a: zero(), b: r }});
        }}
        return None;
    }}
    let (n, c) = fp_sqrt(f2_norm(v));
    if c != zero() {{
        return None;
    }}
    let (x0, c) = fp_sqrt(half_sum(v.a, n));
    if c == zero() && x0 != zero() {{
        return Some(F2 {{ a: x0, b: f2_im(v.b, x0) }});
    }}
    let (x0, c) = fp_sqrt(half_sum(v.a, fp_neg(n)));
    if c == zero() && x0 != zero() {{
        return Some(F2 {{ a: x0, b: f2_im(v.b, x0) }});
    }}
    None
}}

/// u to G1: SWU onto the 11-isogenous curve, the isogeny, then h_eff.
#[inline(never)]
fn map_g1(u: u384) -> Option<G1> {{
    core::internal::revoke_ap_tracking();
    let d = swu1_den(u);
    let x1 = if d == zero() {{ {u384_lit(SWU1_X0)} }} else {{ swu1_x1(d) }};
    let (g1v, x2, g2v) = swu1_g(x1, u);
    let (y, c) = fp_sqrt(g1v);
    let (y2, _) = if c == zero() {{ (y, c) }} else {{ fp_sqrt(g2v) }};
    let (x, y) = if c == zero() {{ (x1, y) }} else {{ (x2, y2) }};
    let y = if sgn0(u) != sgn0(y) {{ fp_neg(y) }} else {{ y }};
    let (xd, yd) = iso1_den(x);
    if xd == zero() || yd == zero() {{
        return None;
    }}
    g1_mul(Some(iso1(G1 {{ x, y }})), {hex(H_EFF_G1)})
}}

/// u to G2: SWU onto the 3-isogenous curve, the isogeny, then the
/// Budroni-Pintore cofactor clearing (equal to multiplying by h_eff).
#[inline(never)]
fn map_g2(u: F2) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let d = swu2_den(u);
    let x1 = if d == f2_zero() {{ F2 {{ a: {u384_lit(SWU2_X0[0])}, b: {u384_lit(SWU2_X0[1])} }} }} else {{ swu2_x1(d) }};
    let (g1v, x2, g2v) = swu2_g(x1, u);
    let (x, y) = match f2_sqrt(g1v) {{
        Some(y) => (x1, y),
        None => (x2, f2_sqrt(g2v).unwrap()),
    }};
    let y = if sgn0_f2(u) != sgn0_f2(y) {{ f2_neg(y) }} else {{ y }};
    let (xd, yd) = iso2_den(x);
    if xd == f2_zero() || yd == f2_zero() {{
        return None;
    }}
    let q = Some(iso2(G2 {{ x, y }}));
    let t1 = g2_neg(g2_mul(q, {hex(XA)}));
    let t2 = psi_opt(q);
    let t3 = psi_opt(psi_opt(g2_add(q, q)));
    let t3 = g2_add(t3, g2_neg(t2));
    let t2 = g2_neg(g2_mul(g2_add(t1, t2), {hex(XA)}));
    let t3 = g2_add(t3, t2);
    let t3 = g2_add(t3, g2_neg(t1));
    g2_add(t3, g2_neg(q))
}}

fn psi_opt(q: Option<G2>) -> Option<G2> {{
    match q {{
        Some(q) => Some(psi(q)),
        None => None,
    }}
}}

// ---- the precompiles --------------------------------------------------------

/// 0x10: MAP_FP_TO_G1, one field element (64 bytes) to a point in G1.
pub fn map_fp_to_g1(input: @Bytes) -> Option<Bytes> {{
    if input.len != 64 {{
        return None;
    }}
    Some(encode_g1(map_g1(read_fp(input, 0)?)))
}}

/// 0x11: MAP_FP2_TO_G2, an Fp2 element (c0, c1; 128 bytes) to a point in G2.
pub fn map_fp2_to_g2(input: @Bytes) -> Option<Bytes> {{
    if input.len != 128 {{
        return None;
    }}
    let a = read_fp(input, 0)?;
    let b = read_fp(input, 64)?;
    Some(encode_g2(map_g2(F2 {{ a, b }})))
}}

/// 0x0b: p + q for two points on G1's curve (no subgroup check).
pub fn g1add(input: @Bytes) -> Option<Bytes> {{
    if input.len != 256 {{
        return None;
    }}
    let p = read_g1(input, 0)?;
    let q = read_g1(input, 128)?;
    Some(encode_g1(g1_add(p, q)))
}}

/// 0x0d: p + q on G2's curve.
pub fn g2add(input: @Bytes) -> Option<Bytes> {{
    if input.len != 512 {{
        return None;
    }}
    let p = read_g2(input, 0)?;
    let q = read_g2(input, 256)?;
    Some(encode_g2(g2_add(p, q)))
}}

/// 0x0c: sum of s_i p_i over k >= 1 (point, scalar) pairs, points in G1.
pub fn g1msm(input: @Bytes) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 160 != 0 {{
        return None;
    }}
    let mut acc: Option<G1> = None;
    let mut off = 0;
    while off < len {{
        let p = read_g1(input, off)?;
        if !in_g1(p) {{
            return None;
        }}
        let s = bytes::load(input, (off + 128).into());
        acc = g1_add(acc, g1_mul(p, s));
        off += 160;
    }}
    Some(encode_g1(acc))
}}

/// 0x0e: sum of s_i q_i over k >= 1 pairs, points in G2.
pub fn g2msm(input: @Bytes) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 288 != 0 {{
        return None;
    }}
    let mut acc: Option<G2> = None;
    let mut off = 0;
    while off < len {{
        let q = read_g2(input, off)?;
        if !in_g2(q) {{
            return None;
        }}
        let s = bytes::load(input, (off + 256).into());
        acc = g2_add(acc, g2_mul(q, s));
        off += 288;
    }}
    Some(encode_g2(acc))
}}

/// 0x0f: 1 if the product of e(p_i, q_i) over k >= 1 pairs is 1, else 0.
pub fn pairing(input: @Bytes) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 384 != 0 {{
        return None;
    }}
    let mut f = f12_one();
    let mut any = false;
    let mut off = 0;
    while off < len {{
        let p = read_g1(input, off)?;
        let q = read_g2(input, off + 128)?;
        off += 384;
        if !in_g1(p) || !in_g2(q) {{
            return None;
        }}
        if let (Some(p), Some(q)) = (p, q) {{
            f = mul12(f, miller(q, p));
            any = true;
        }}
    }}
    let one = !any || final_exp(f) == f12_one();
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, if one {{ 1 }} else {{ 0 }});
    Some(bytes::finish(b))
}}
'''
open(sys.argv[1], 'w').write(src)
print("written", len(src.splitlines()), "lines")
