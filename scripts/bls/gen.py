"""Generate runtime/rt/bls.cairo: the EIP-2537 bls12-381 precompiles on
Cairo's modular-arithmetic builtins, from the reference in ref.py.

    uv run --with py_ecc scripts/bls/gen.py runtime/rt/bls.cairo
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from circuits import (Circ, Tower, emit, f12_expr, f12_in, flat12, flat_g2, fp_chord, fp_tangent, g1_expr, g1_in,
                      g2_expr, g2_in, mul, neg, prelude, sub)
from ref import (B2, BETA, GAMMA, H_EFF_G1, H_EFF_G2, ISO1, ISO2, P, PSI_X, PSI_Y, R, TAU_G2, XA, XI, XSEGS, g1 as to_g1,
                 g2 as to_g2, inv2, mul2)
import py_ecc.bls12_381 as PB
from circuits import ONE, add, k4_expr, k4_in, limbs
from circuits import inv as circuit_inv

T = Tower(XI, GAMMA)
fns = []


def circuit(name, sig, build_outs, build_expr, fallible=False):
    c = Circ(name, P)
    outs = build_outs(c)
    fns.append(emit(c, sig, outs, build_expr, fallible))


circuit("mul12", "f: F12, g: F12) -> F12", lambda c: flat12(T.mul12(c, f12_in(c, "f"), f12_in(c, "g"))), f12_expr(0))
circuit("frob12", "f: F12) -> F12", lambda c: flat12(T.frob12(c, f12_in(c, "f"))), f12_expr(0))
circuit("conj12", "f: F12) -> F12", lambda c: flat12(T.conj12(c, f12_in(c, "f"))), f12_expr(0))
circuit("easy", "f: F12) -> F12", lambda c: flat12(T.easy(c, f12_in(c, "f"))), f12_expr(0))


# Cyclotomic squarings (k in a row), for the hard part of the final
# exponentiation: runs of the chain of |x| (XSEGS) split into 4s and 1s.
def cyc(k):
    def build(c):
        f = f12_in(c, "f")
        for _ in range(k):
            f = T.cyc_sq(c, f)
        return flat12(f)
    return build


circuit("cyc1", "f: F12) -> F12", cyc(1), f12_expr(0))


# Runs of squarings in compressed form (Karabina): ksq1, ksq4 on K4, then
# kdec back to Fp12 (None when f1 = 0: then exp_x squares uncompressed).
def ksq(k):
    def build(c):
        g = k4_in(c, "g")
        for _ in range(k):
            g = T.ksq(c, g)
        return [s for v in g for s in v]
    return build


circuit("ksq1", "g: K4) -> K4", ksq(1), k4_expr(0))
circuit("ksq4", "g: K4) -> K4", ksq(4), k4_expr(0))
circuit("kdec", "g: K4) -> F12", lambda c: flat12(T.kdec(c, k4_in(c, "g"))), f12_expr(0), fallible=True)


def line(c, l, t, pa, pb):
    """M-type twist, scaled by w^3 / y_P: with pa = 1/y_P and pb = -x_P/y_P,
    (l x_T - y_T) pa + (l pb) w^2 + w^3."""
    return T.scl(c, T.sub(c, T.mul(c, l, t[0]), t[1]), pa), T.scl(c, l, pb)


def mul_line(c, f, l0, l2):
    return T.mul_sparse(c, f, [(0, l0), (2, l2), (3, ONE)])


def miller_dbl(sq):
    def build(c):
        f = f12_in(c, "f"); t = g2_in(c, "t"); pa = c.inp("p.x"); pb = c.inp("p.y")
        if sq:
            f = T.sq12(c, f)
        l, t2 = T.tangent(c, t)
        return flat12(mul_line(c, f, *line(c, l, t, pa, pb))) + flat_g2(t2)
    return build


def miller_add(c):
    f = f12_in(c, "f"); t = g2_in(c, "t"); q = g2_in(c, "q"); pa = c.inp("p.x"); pb = c.inp("p.y")
    l, t2 = T.chord(c, t, q)
    return flat12(mul_line(c, f, *line(c, l, t, pa, pb))) + flat_g2(t2)


def miller_prep(c):
    x, y = g1_in(c, "p")
    a = circuit_inv(c, y)
    return [a, neg(c, mul(c, x, a))]


circuit("miller_dbl_sq", "f: F12, t: G2, p: G1) -> (F12, G2)", miller_dbl(True), f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_dbl", "f: F12, t: G2, p: G1) -> (F12, G2)", miller_dbl(False), f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_add", "f: F12, t: G2, q: G2, p: G1) -> (F12, G2)", miller_add, f"({f12_expr(0)}, {g2_expr(12)})")
circuit("miller_prep", "p: G1) -> G1", miller_prep, g1_expr(0))



# Strict affine steps (None on an exceptional case: see ref.py's chain):
# k doublings of t, then (with `add`) t + q.
def g2_steps(k, add_q):
    def build(c):
        t = g2_in(c, "t")
        q = g2_in(c, "q") if add_q else None
        for _ in range(k):
            t = T.tangent(c, t)[1]
        if add_q:
            t = T.chord(c, t, q)[1]
        return flat_g2(t)
    return build


def g1_steps(k, add_q):
    def build(c):
        t = g1_in(c, "t")
        q = g1_in(c, "q") if add_q else None
        for _ in range(k):
            t = fp_tangent(c, t)
        if add_q:
            t = fp_chord(c, t, q)
        return list(t)
    return build


for k, a in ((0, True), (1, False), (1, True), (4, False), (4, True)):
    name = f"g2_d{k}" + ("a" if a else "")
    sig = "t: G2, q: G2) -> G2" if a else "t: G2) -> G2"
    circuit(name, sig, g2_steps(k, a), g2_expr(0), fallible=True)
for k, a in ((0, True), (1, False), (1, True), (4, False), (4, True)):
    name = f"g1_d{k}" + ("a" if a else "")
    sig = "t: G1, q: G1) -> G1" if a else "t: G1) -> G1"
    circuit(name, sig, g1_steps(k, a), g1_expr(0), fallible=True)




def g1_endo(c):
    """phi(p) + [x^2]p, as (BETA p.x - t.x, p.y + t.y) with t = [x^2]p."""
    p = g1_in(c, "p"); t = g1_in(c, "t")
    return [sub(c, mul(c, c.const(BETA), p[0]), t[0]), add(c, p[1], t[1])]


def g2_endo(c):
    """psi(q) - [x]q, as psi(q) - (t.x, -t.y) with t = [|x|]q."""
    q = g2_in(c, "q"); t = g2_in(c, "t")
    px, py = T.mul(c, T.conj(c, q[0]), T.const(c, PSI_X)), T.mul(c, T.conj(c, q[1]), T.const(c, PSI_Y))
    return list(T.sub(c, px, t[0])) + list(T.add(c, py, t[1]))


def g2_psis(c):
    """-psi(q), psi^2(q), -psi^3(q): [|x|^i]q for q in G2."""
    q = g2_in(c, "q")
    def psi(q): return (T.mul(c, T.conj(c, q[0]), T.const(c, PSI_X)), T.mul(c, T.conj(c, q[1]), T.const(c, PSI_Y)))
    q1 = psi(q); q2 = psi(q1); q3 = psi(q2)
    return flat_g2((q1[0], T.neg(c, q1[1]))) + flat_g2(q2) + flat_g2((q3[0], T.neg(c, q3[1])))


circuit("g1_endo", "p: G1, t: G1) -> (u384, u384)", g1_endo, "(@0@, @1@)")
circuit("g2_endo", "q: G2, t: G2) -> (F2, F2)", g2_endo, "(F2 { a: @0@, b: @1@ }, F2 { a: @2@, b: @3@ })")
circuit("g2_psis", "q: G2) -> (G2, G2, G2)", g2_psis, f"({g2_expr(0)}, {g2_expr(4)}, {g2_expr(8)})")


def g1_curve(c):
    x, y = g1_in(c, "p")
    return [sub(c, sub(c, mul(c, y, y), mul(c, mul(c, x, x), x)), c.const(4))]


def g2_curve(c):
    x, y = g2_in(c, "q")
    d = T.sub(c, T.sub(c, T.sq(c, y), T.mul(c, T.sq(c, x), x)), T.const(c, B2))
    return [d[0], d[1]]


circuit("g1_curve", "p: G1) -> u384", g1_curve, "@0@")
circuit("g2_curve", "q: G2) -> F2", g2_curve, "F2 { a: @0@, b: @1@ }")


def g1_rhs(c):
    x = c.inp("x")
    return [add(c, mul(c, mul(c, x, x), x), c.const(4))]


circuit("g1_rhs", "x: u384) -> u384", g1_rhs, "@0@")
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
    return (f"mk_g2(F2 {{ a: {u384_lit(q[0][0])}, b: {u384_lit(q[0][1])} }}, "
            f"F2 {{ a: {u384_lit(q[1][0])}, b: {u384_lit(q[1][1])} }})")


assert all(k % 4 == 0 for k, a in XSEGS if not a)
XSEGS_LIT = ", ".join(f"({k}, {'true' if a else 'false'})" for k, a in XSEGS)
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

/// A cyclotomic Fp12 element compressed to (f2, f4, f1, f5) (Karabina).
#[derive(Copy, Drop)]
struct K4V {{
    g1: F2,
    g2: F2,
    g3: F2,
    g5: F2,
}}

type K4 = Box<K4V>;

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
    let q = mk_g2(F2 {{ a: xa, b: xb }}, F2 {{ a: ya, b: yb }});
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
        None => mk_g2(f2_zero(), f2_zero()),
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
            return g1_d1(p);
        }}
        return None;
    }}
    g1_d0a(p, q)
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
            return g2_d1(p);
        }}
        return None;
    }}
    g2_d0a(p, q)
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

/// [|x|]q by the chain of |x|'s bits; None on an exceptional step (a
/// doubling of y = 0 or an addition of +-q), which needs k q = O for some
/// 0 < k < 2^66: never for q of order r.
fn g2_xmul(q: G2) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let mut t = q;
    for seg in xsegs() {{
        let (mut k, a) = *seg;
        while k > 4 {{
            t = g2_d4(t)?;
            k -= 4;
        }}
        if !a {{
            t = g2_d4(t)?;
        }} else if k == 4 {{
            t = g2_d4a(t, q)?;
        }} else {{
            while k > 1 {{
                t = g2_d1(t)?;
                k -= 1;
            }}
            t = g2_d1a(t, q)?;
        }}
    }}
    Some(t)
}}

/// [|x|]p by the same chain (None on an exceptional step).
fn g1_xmul(p: G1) -> Option<G1> {{
    core::internal::revoke_ap_tracking();
    let mut t = p;
    for seg in xsegs() {{
        let (mut k, a) = *seg;
        while k > 4 {{
            t = g1_d4(t)?;
            k -= 4;
        }}
        if !a {{
            t = g1_d4(t)?;
        }} else if k == 4 {{
            t = g1_d4a(t, p)?;
        }} else {{
            while k > 1 {{
                t = g1_d1(t)?;
                k -= 1;
            }}
            t = g1_d1a(t, p)?;
        }}
    }}
    Some(t)
}}

/// The chain of |x| after its leading bit: runs of k doublings, each but
/// the last followed by an addition of the base (a).
fn xsegs() -> Span<(u32, bool)> {{
    array![{XSEGS_LIT}].span()
}}

/// p in G1, or infinity: phi(p) = -[x^2]p with phi(x, y) = (BETA x, y)
/// (Scott, "A note on group membership tests for G1, G2 and GT on BLS
/// pairing-friendly curves", 2021; checked on every small-order point in
/// scripts/bls/ref.py). An exceptional step means p has order below 2^66.
fn in_g1(p: Option<G1>) -> bool {{
    let p = match p {{
        Some(p) => p,
        None => {{ return true; }},
    }};
    let t = match g1_xmul(p) {{
        Some(t) => t,
        None => {{ return false; }},
    }};
    let t = match g1_xmul(t) {{
        Some(t) => t,
        None => {{ return false; }},
    }};
    let (a, b) = g1_endo(p, t);
    a == zero() && b == zero()
}}

/// q in G2, or infinity: psi(q) = [x]q (same note).
fn in_g2(q: Option<G2>) -> bool {{
    let q = match q {{
        Some(q) => q,
        None => {{ return true; }},
    }};
    let t = match g2_xmul(q) {{
        Some(t) => t,
        None => {{ return false; }},
    }};
    let (a, b) = g2_endo(q, t);
    a == f2_zero() && b == f2_zero()
}}

/// p in G1, or infinity, by the definition of G1: [r]p = O (g1_mul over
/// the bits of r). The check of the proved mode (hyperdrive.toml
/// `[precompiles] proved_g2`; G2Subgroup.lean `inG1R_iff`).
fn in_g1_r(p: Option<G1>) -> bool {{
    match g1_mul(p, R) {{
        Some(_) => false,
        None => true,
    }}
}}

/// q in G2, or infinity, by the definition: [r]q = O (`inG2R_iff`).
fn in_g2_r(q: Option<G2>) -> bool {{
    match g2_mul(q, R) {{
        Some(_) => false,
        None => true,
    }}
}}

/// The G1 subgroup check of the mode: in_g1_r if proved, else in_g1.
fn g1_member(p: Option<G1>, proved: bool) -> bool {{
    if proved {{
        in_g1_r(p)
    }} else {{
        in_g1(p)
    }}
}}

/// The G2 subgroup check of the mode: in_g2_r if proved, else in_g2.
fn g2_member(q: Option<G2>, proved: bool) -> bool {{
    if proved {{
        in_g2_r(q)
    }} else {{
        in_g2(q)
    }}
}}

/// (v / 2^128, v % 2^128) digits of v in base 16, most significant first,
/// leading zeros dropped.
fn nibbles(s: u256) -> Array<u8> {{
    let mut rev: Array<u8> = array![];
    let sixteen: NonZero<u128> = 16;
    let mut lo = s.low;
    let mut hi = s.high;
    while hi != 0 || lo != 0 {{
        let mut k: u32 = 0;
        // 32 nibbles of the low half while the high half remains.
        while k < 32 && (lo != 0 || hi != 0) {{
            let (q, r) = DivRem::div_rem(lo, sixteen);
            rev.append(r.try_into().unwrap());
            lo = q;
            k += 1;
        }}
        if hi == 0 {{
            break;
        }}
        while k < 32 {{
            rev.append(0);
            k += 1;
        }}
        lo = hi;
        hi = 0;
    }}
    let mut out: Array<u8> = array![];
    let mut sp = rev.span();
    while let Some(n) = sp.pop_back() {{
        out.append(*n);
    }}
    out
}}

/// s p for p in G1 (s mod r): 4-bit windows from the top over the table
/// j p (0 < j < 16). For 0 < s < r every step is a proper doubling or a sum
/// of points k p and j p with k != +-j mod r, so the strict circuits
/// succeed; Some(None) for s = 0.
fn g1_smul_fast(p: G1, s: u256) -> Option<Option<G1>> {{
    core::internal::revoke_ap_tracking();
    let nib = nibbles(s);
    if nib.len() == 0 {{
        return Some(None);
    }}
    let mut tab: Array<G1> = array![p, g1_d1(p)?];
    let mut j = 2;
    while j < 15 {{
        tab.append(g1_d0a(*tab.at(j - 1), p)?);
        j += 1;
    }}
    let mut sp = nib.span();
    let top: u32 = (*sp.pop_front().unwrap()).into();
    let mut acc = *tab.at(top - 1);
    while let Some(n) = sp.pop_front() {{
        let n: u32 = (*n).into();
        acc = if n == 0 {{ g1_d4(acc)? }} else {{ g1_d4a(acc, *tab.at(n - 1))? }};
    }}
    Some(Some(acc))
}}

/// s p for p in G1 (or infinity), any 256-bit s.
fn g1_smul(p: Option<G1>, s: u256) -> Option<G1> {{
    let pt = match p {{
        Some(pt) => pt,
        None => {{ return None; }},
    }};
    let s = s % R;
    match g1_smul_fast(pt, s) {{
        Some(r) => r,
        None => g1_mul(p, s),
    }}
}}

/// s q for q in G2 (s mod r) by GLS: psi(q) = [x]q, so with
/// s = d0 + d1 |x| + d2 |x|^2 + d3 |x|^3 (digits below |x| < 2^64),
/// s q = d0 q + d1 (-psi q) + d2 psi^2 q + d3 (-psi^3 q): one double-and-add
/// over the digits' bits with the 15 subset sums. None on an exceptional
/// step (then g2_mul decides); Some(None) for s = 0.
fn g2_smul_fast(q: G2, s: u256) -> Option<Option<G2>> {{
    core::internal::revoke_ap_tracking();
    if s == 0 {{
        return Some(None);
    }}
    let xa: NonZero<u256> = {hex(XA)};
    let (s, d0) = DivRem::div_rem(s, xa);
    let (s, d1) = DivRem::div_rem(s, xa);
    let (d3, d2) = DivRem::div_rem(s, xa);
    let (mut d0, mut d1, mut d2, mut d3) = (d0.low, d1.low, d2.low, d3.low);
    let (q1, q2, q3) = g2_psis(q);
    let t3 = g2_d0a(q1, q)?;
    let mut tab: Array<G2> = array![q, q1, t3, q2, g2_d0a(q2, q)?, g2_d0a(q2, q1)?, g2_d0a(q2, t3)?, q3];
    let mut i = 0;
    while i < 7 {{
        tab.append(g2_d0a(q3, *tab.at(i))?);
        i += 1;
    }}
    // Bits b of the digits, least significant first: sum bit_b(d_i) 2^i.
    let two: NonZero<u128> = 2;
    let mut idx: Array<u32> = array![];
    while d0 != 0 || d1 != 0 || d2 != 0 || d3 != 0 {{
        let (a0, b0) = DivRem::div_rem(d0, two);
        let (a1, b1) = DivRem::div_rem(d1, two);
        let (a2, b2) = DivRem::div_rem(d2, two);
        let (a3, b3) = DivRem::div_rem(d3, two);
        idx.append((b0 + 2 * b1 + 4 * b2 + 8 * b3).try_into().unwrap());
        d0 = a0;
        d1 = a1;
        d2 = a2;
        d3 = a3;
    }}
    let mut sp = idx.span();
    let top = *sp.pop_back().unwrap();
    let mut acc = *tab.at(top - 1);
    while let Some(k) = sp.pop_back() {{
        acc = if *k == 0 {{ g2_d1(acc)? }} else {{ g2_d1a(acc, *tab.at(*k - 1))? }};
    }}
    Some(Some(acc))
}}

/// s q for q in G2 (or infinity), any 256-bit s.
fn g2_smul(q: Option<G2>, s: u256) -> Option<G2> {{
    let qq = match q {{
        Some(qq) => qq,
        None => {{ return None; }},
    }};
    let s = s % R;
    match g2_smul_fast(qq, s) {{
        Some(r) => r,
        None => g2_mul(q, s),
    }}
}}

// ---- pairing ----------------------------------------------------------------

/// Bits of |x| after the leading one.
fn x_bits() -> Span<u8> {{
    array![{", ".join(bin(XA)[3:])}].span()
}}

/// The Miller loop over |x| of every pair (q, miller_prep(p)) at once, f
/// squared once per step (no conjugation for x < 0: it inverts every factor
/// alike, so "product == 1" is unchanged). For q of order r the loop never
/// meets t = +-q.
#[inline(never)]
fn miller(pairs: Span<(G2, G1)>) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut ts: Array<G2> = array![];
    for pr in pairs {{
        let (q, _) = *pr;
        ts.append(q);
    }}
    for bit in x_bits() {{
        let mut next: Array<G2> = array![];
        let mut i = 0;
        for pr in pairs {{
            let (_, p) = *pr;
            let (f2, t2) = if i == 0 {{ miller_dbl_sq(f, *ts.at(i), p) }} else {{ miller_dbl(f, *ts.at(i), p) }};
            f = f2;
            next.append(t2);
            i += 1;
        }}
        ts = next;
        if *bit == 1 {{
            let mut next: Array<G2> = array![];
            let mut i = 0;
            for pr in pairs {{
                let (q, p) = *pr;
                let (f3, t3) = miller_add(f, *ts.at(i), q, p);
                f = f3;
                next.append(t3);
                i += 1;
            }}
            ts = next;
        }}
    }}
    f
}}

/// r^(2^k) for r in the cyclotomic subgroup: one Granger-Scott squaring
/// for k = 1, else k compressed squarings (Karabina) and one
/// decompression, or k Granger-Scott squarings if that fails.
fn cyc_pow(r: F12, k: u32) -> F12 {{
    core::internal::revoke_ap_tracking();
    if k == 1 {{
        return cyc1(r);
    }}
    let mut g = BoxTrait::new(K4V {{ g1: r.c2, g2: r.c4, g3: r.c1, g5: r.c5 }});
    let mut j = k;
    while j >= 4 {{
        g = ksq4(g);
        j -= 4;
    }}
    while j > 0 {{
        g = ksq1(g);
        j -= 1;
    }}
    if let Some(v) = kdec(g) {{
        return v;
    }}
    let mut r = r;
    let mut j = k;
    while j > 0 {{
        r = cyc1(r);
        j -= 1;
    }}
    r
}}

/// f^x for f in the cyclotomic subgroup (x < 0: conj is the inverse there):
/// cyclotomic squarings and multiplications along the bits of |x|.
#[inline(never)]
fn exp_x(f: F12) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut r = f;
    for seg in xsegs() {{
        let (k, a) = *seg;
        r = cyc_pow(r, k);
        if a {{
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
    let t3 = mul12(mul12(exp_x(fx), cyc1(conj12(fx))), f);
    let t2 = exp_x(t3);
    let t1 = mul12(exp_x(t2), conj12(t3));
    let t0 = mul12(exp_x(t1), mul12(cyc1(f), f));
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
        Some(q) => Some(mk_g2(q.x, f2_neg(q.y))),
        None => None,
    }}
}}

/// A compressed G1 point (48 bytes, ZCash format) at `off`, in G1: the
/// top three bits are the compression, infinity and sign flags.
fn read_compressed(input: @Bytes, off: u32, proved: bool) -> Option<Option<G1>> {{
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
    let (y, check) = fp_sqrt(g1_rhs(x));
    if check != zero() {{
        return None;
    }}
    let (yh, yl) = from_u384(y);
    let big = yh > HALF_HI || (yh == HALF_HI && yl > HALF_LO);
    let y = if big == largest {{ y }} else {{ fp_neg(y) }};
    let p = Some(G1 {{ x, y }});
    if !g1_member(p, proved) {{
        return None;
    }}
    Some(p)
}}

/// 0x0a: KZG point evaluation. Input: versioned_hash, z, y (32 bytes each),
/// commitment, proof (48 bytes each, compressed G1). Checks the versioned
/// hash (0x01 ++ sha256(commitment)[1..]), z, y < r, and
/// e(C - [y]G1, -G2) e(proof, [tau - z]G2) == 1. Returns
/// FIELD_ELEMENTS_PER_BLOB (4096) and the BLS modulus r; None otherwise.
pub fn kzg(input: @Bytes, proved: bool) -> Option<Bytes> {{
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
    let c = read_compressed(input, 96, proved)?;
    let w = read_compressed(input, 144, proved)?;
    let pmy = g1_add(c, g1_neg(g1_smul(Some(g1_gen()), y)));
    let xmz = g2_add(Some(tau_g2()), g2_neg(g2_smul(Some(g2_gen()), z)));
    let mut pairs: Array<(G2, G1)> = array![];
    if let (Some(p), Some(q)) = (pmy, g2_neg(Some(g2_gen()))) {{
        pairs.append((q, miller_prep(p)));
    }}
    if let (Some(p), Some(q)) = (w, xmz) {{
        pairs.append((q, miller_prep(p)));
    }}
    if pairs.len() > 0 && final_exp(miller(pairs.span())).unbox() != f12_one().unbox() {{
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
    // h_eff = |x| + 1.
    let q = iso1(G1 {{ x, y }});
    match g1_xmul(q) {{
        Some(t) => g1_add(Some(t), Some(q)),
        None => g1_mul(Some(q), {hex(H_EFF_G1)}),
    }}
}}

/// u to the twist: SWU onto the 3-isogenous curve, then the isogeny; None
/// when a denominator of the isogeny vanishes (the identity).
#[inline(never)]
fn map_iso2(u: F2) -> Option<G2> {{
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
    Some(iso2(mk_g2(x, y)))
}}

/// u to G2: map_iso2, then the Budroni-Pintore cofactor clearing h(psi)
/// (equal to multiplying by h_eff given the Frobenius relation of psi and
/// the order of the twist, BlsG2.lean `clearG2_heff`).
#[inline(never)]
fn map_g2(u: F2) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let q = match map_iso2(u) {{
        Some(q) => Some(q),
        None => {{ return None; }},
    }};
    let t1 = g2_neg(g2_xmul_any(q));
    let t2 = psi_opt(q);
    let t3 = psi_opt(psi_opt(g2_add(q, q)));
    let t3 = g2_add(t3, g2_neg(t2));
    let t2 = g2_neg(g2_xmul_any(g2_add(t1, t2)));
    let t3 = g2_add(t3, t2);
    let t3 = g2_add(t3, g2_neg(t1));
    g2_add(t3, g2_neg(q))
}}

/// u to G2 by RFC 9380's definition clear_cofactor(P) = h_eff P: map_iso2,
/// then g2_mul_wide by h_eff (the proved mode; BlsG2.lean `mapG2Heff_some`).
#[inline(never)]
fn map_g2_heff(u: F2) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let q = match map_iso2(u) {{
        Some(q) => Some(q),
        None => {{ return None; }},
    }};
    g2_mul_wide(q, heff_limbs())
}}

/// h_eff of RFC 9380 8.8.2 (BLS12381G2) in 256-bit limbs, most
/// significant first.
fn heff_limbs() -> Span<u256> {{
    array![{", ".join(hex((H_EFF_G2 >> (256 * i)) % (1 << 256)) for i in (2, 1, 0))}].span()
}}

/// s q, s = sum of limbs[i] 2^(256 (n - 1 - i)) (most significant limb
/// first): double-and-add over every bit of every limb, as g2_mul.
#[inline(never)]
fn g2_mul_wide(q: Option<G2>, limbs: Span<u256>) -> Option<G2> {{
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G2> = None;
    for l in limbs {{
        let s = *l;
        let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
        while bit != 0 {{
            acc = g2_add(acc, acc);
            if s & bit != 0 {{
                acc = g2_add(acc, q);
            }}
            bit /= 2;
        }}
    }}
    acc
}}

/// [|x|]q for any q on the curve (or infinity): the chain, or g2_mul if
/// the chain meets an exceptional step.
fn g2_xmul_any(q: Option<G2>) -> Option<G2> {{
    let qq = match q {{
        Some(qq) => qq,
        None => {{ return None; }},
    }};
    match g2_xmul(qq) {{
        Some(t) => Some(t),
        None => g2_mul(q, {hex(XA)}),
    }}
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

/// 0x11: MAP_FP2_TO_G2, an Fp2 element (c0, c1; 128 bytes) to a point in G2
/// (map_g2_heff if proved, else map_g2).
pub fn map_fp2_to_g2(input: @Bytes, proved: bool) -> Option<Bytes> {{
    if input.len != 128 {{
        return None;
    }}
    let a = read_fp(input, 0)?;
    let b = read_fp(input, 64)?;
    let u = F2 {{ a, b }};
    Some(encode_g2(if proved {{ map_g2_heff(u) }} else {{ map_g2(u) }}))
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
pub fn g1msm(input: @Bytes, proved: bool) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 160 != 0 {{
        return None;
    }}
    let mut acc: Option<G1> = None;
    let mut off = 0;
    while off < len {{
        let p = read_g1(input, off)?;
        if !g1_member(p, proved) {{
            return None;
        }}
        let s = bytes::load(input, (off + 128).into());
        acc = g1_add(acc, g1_smul(p, s));
        off += 160;
    }}
    Some(encode_g1(acc))
}}

/// 0x0e: sum of s_i q_i over k >= 1 pairs, points in G2.
pub fn g2msm(input: @Bytes, proved: bool) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 288 != 0 {{
        return None;
    }}
    let mut acc: Option<G2> = None;
    let mut off = 0;
    while off < len {{
        let q = read_g2(input, off)?;
        if !g2_member(q, proved) {{
            return None;
        }}
        let s = bytes::load(input, (off + 256).into());
        acc = g2_add(acc, g2_smul(q, s));
        off += 288;
    }}
    Some(encode_g2(acc))
}}

/// 0x0f: 1 if the product of e(p_i, q_i) over k >= 1 pairs is 1, else 0.
pub fn pairing(input: @Bytes, proved: bool) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 384 != 0 {{
        return None;
    }}
    let mut pairs: Array<(G2, G1)> = array![];
    let mut off = 0;
    while off < len {{
        let p = read_g1(input, off)?;
        let q = read_g2(input, off + 128)?;
        off += 384;
        if !g1_member(p, proved) || !g2_member(q, proved) {{
            return None;
        }}
        if let (Some(p), Some(q)) = (p, q) {{
            pairs.append((q, miller_prep(p)));
        }}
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
