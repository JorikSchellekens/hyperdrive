"""Generate runtime/rt/pairing.cairo: the bn254 pairing check on Cairo's
modular-arithmetic builtins (core::circuit). Every heavy operation is written
once below as symbolic Fp arithmetic (the formulas of ref.py, which is
checked against py_ecc) and emitted as one circuit.

    uv run --with py_ecc scripts/pairing/ref.py        # self-checks
    uv run --with py_ecc scripts/pairing/gen.py runtime/rt/pairing.cairo
    uv run --with py_ecc scripts/pairing/vectors.py examples/Pairing.scenario
"""
import sys
from ref import GAMMA, B2, ATE, X, R, P

# ---------------------------------------------------------------- symbolic Fp
class Circ:
    def __init__(self, name):
        self.name, self.inputs, self.lines, self.n = name, [], [], 0
        self.consts = {}
    def inp(self, expr):
        """A circuit input whose value is the Cairo u384 expression `expr`."""
        i = len(self.inputs)
        self.inputs.append(expr)
        return f"in{i}"
    def const(self, v):
        v %= P
        if v not in self.consts:
            self.consts[v] = self.inp(f"u384_const({v})")
        return self.consts[v]
    def gate(self, op, a, b=None):
        g = f"g{self.n}"; self.n += 1
        self.lines.append(f"    let {g} = {op}({a}{', ' + b if b else ''});")
        return g

def add(c, a, b): return c.gate("circuit_add", a, b)
def sub(c, a, b): return c.gate("circuit_sub", a, b)
def mul(c, a, b): return c.gate("circuit_mul", a, b)
def inv(c, a): return c.gate("circuit_inverse", a)
def neg(c, a): return sub(c, c.const(0), a)

# Fp2 as (a, b) of symbols
def f2add(c, x, y): return (add(c, x[0], y[0]), add(c, x[1], y[1]))
def f2sub(c, x, y): return (sub(c, x[0], y[0]), sub(c, x[1], y[1]))
def f2neg(c, x): return (neg(c, x[0]), neg(c, x[1]))
def f2mul(c, x, y):
    ac = mul(c, x[0], y[0]); bd = mul(c, x[1], y[1])
    m = mul(c, add(c, x[0], x[1]), add(c, y[0], y[1]))
    return (sub(c, ac, bd), sub(c, sub(c, m, ac), bd))
def f2sq(c, x):
    # (a + bu)^2 = (a + b)(a - b) + 2ab u
    a, b = x
    ab = mul(c, a, b)
    return (mul(c, add(c, a, b), sub(c, a, b)), add(c, ab, ab))
def f2scl(c, x, k): return (mul(c, x[0], k), mul(c, x[1], k))
def f2conj(c, x): return (x[0], neg(c, x[1]))
def f2xi(c, x):
    nine = c.const(9)
    return (sub(c, mul(c, nine, x[0]), x[1]), add(c, x[0], mul(c, nine, x[1])))
def f2inv(c, x):
    n = add(c, mul(c, x[0], x[0]), mul(c, x[1], x[1]))
    i = inv(c, n)
    return (mul(c, x[0], i), neg(c, mul(c, x[1], i)))
def f2const(c, v): return (c.const(v[0]), c.const(v[1]))

# Fp12 = Fp2[w]/(w^6 - xi): list of 6 Fp2 (None = known zero)
def f12mul(c, f, g):
    acc = [None] * 11
    for i in range(6):
        if f[i] is None: continue
        for j in range(6):
            if g[j] is None: continue
            t = f2mul(c, f[i], g[j])
            acc[i + j] = t if acc[i + j] is None else f2add(c, acc[i + j], t)
    out = acc[:6]
    for k in range(6, 11):
        if acc[k] is None: continue
        t = f2xi(c, acc[k])
        out[k - 6] = t if out[k - 6] is None else f2add(c, out[k - 6], t)
    return out
def f12sq(c, f):
    # symmetric schoolbook: c_i c_j counted twice for i != j
    acc = [None] * 11
    for i in range(6):
        for j in range(i, 6):
            if i == j:
                t = f2sq(c, f[i])
            else:
                t = f2mul(c, f[i], f[j]); t = f2add(c, t, t)
            acc[i + j] = t if acc[i + j] is None else f2add(c, acc[i + j], t)
    out = acc[:6]
    for k in range(6, 11):
        t = f2xi(c, acc[k])
        out[k - 6] = f2add(c, out[k - 6], t)
    return out
def f12conj(c, f): return [f[i] if i % 2 == 0 else f2neg(c, f[i]) for i in range(6)]
def f12frob(c, f):
    return [f2conj(c, f[0])] + [f2mul(c, f2conj(c, f[i]), f2const(c, GAMMA[i])) for i in range(1, 6)]
def f6inv(c, a0, a1, a2):
    t0 = f2sub(c, f2mul(c, a0, a0), f2xi(c, f2mul(c, a1, a2)))
    t1 = f2sub(c, f2xi(c, f2mul(c, a2, a2)), f2mul(c, a0, a1))
    t2 = f2sub(c, f2mul(c, a1, a1), f2mul(c, a0, a2))
    d = f2add(c, f2mul(c, a0, t0), f2xi(c, f2add(c, f2mul(c, a2, t1), f2mul(c, a1, t2))))
    di = f2inv(c, d)
    return f2mul(c, t0, di), f2mul(c, t1, di), f2mul(c, t2, di)
def f12inv(c, f):
    cj = f12conj(c, f)
    nn = f12mul(c, f, cj)
    i0, i2, i4 = f6inv(c, nn[0], nn[2], nn[4])
    return f12mul(c, cj, [i0, None, i2, None, i4, None])

# Miller-loop pieces (ref.py: step_dbl, step_add, line)
def line(c, l, T, xp, yp):
    return [(yp, c.const(0)), f2neg(c, f2scl(c, l, xp)), None, f2sub(c, f2mul(c, l, T[0]), T[1]), None, None]
def step_dbl(c, T, xp, yp):
    x, y = T
    l = f2mul(c, f2scl(c, f2sq(c, x), c.const(3)), f2inv(c, f2add(c, y, y)))
    x3 = f2sub(c, f2sub(c, f2sq(c, l), x), x)
    return (x3, f2sub(c, f2mul(c, l, f2sub(c, x, x3)), y)), line(c, l, T, xp, yp)
def step_add(c, T, Q, xp, yp):
    l = f2mul(c, f2sub(c, Q[1], T[1]), f2inv(c, f2sub(c, Q[0], T[0])))
    x3 = f2sub(c, f2sub(c, f2sq(c, l), T[0]), Q[0])
    return (x3, f2sub(c, f2mul(c, l, f2sub(c, T[0], x3)), T[1])), line(c, l, T, xp, yp)

# ---------------------------------------------------------------- emission
def f12_in(c, v):  # v: Cairo F12 expression
    return [(c.inp(f"{v}.c{i}.a"), c.inp(f"{v}.c{i}.b")) for i in range(6)]
def f2_in(c, v): return (c.inp(f"{v}.a"), c.inp(f"{v}.b"))
def pt_in(c, v): return (f2_in(c, f"{v}.x"), f2_in(c, f"{v}.y"))

def emit(c, sig, outs, build):
    """`outs`: list of symbols; `build`: Cairo expression over o0..oN."""
    names = []
    seen = {}
    for s in outs:
        if s in seen:  # an output listed twice: reuse the value
            names.append(seen[s]); continue
        seen[s] = f"o{len(seen)}"
        names.append(seen[s])
    uniq = list(seen.keys())
    body = [f"#[inline(never)]", f"fn {c.name}({sig} {{", "    core::internal::revoke_ap_tracking();"]
    for i in range(len(c.inputs)):
        body.append(f"    let in{i} = CircuitElement::<CircuitInput<{i}>> {{}};")
    body += c.lines
    tup = "(" + ", ".join(uniq) + ("," if len(uniq) == 1 else "") + ")"
    body.append(f"    let outputs = {tup}")
    body.append("        .new_inputs()")
    for e in c.inputs:
        body.append(f"        .next({e})")
    body.append("        .done()")
    body.append("        .eval(modulus())")
    body.append("        .unwrap();")
    for s, nm in seen.items():
        body.append(f"    let {nm} = outputs.get_output({s});")
    # map duplicate names back
    expr = build
    for i, nm in enumerate(names):
        expr = expr.replace(f"@{i}@", nm)
    body.append(f"    {expr}")
    body.append("}")
    return "\n".join(body)

def f12_expr(start):
    return "F12 { " + ", ".join(f"c{i}: F2 {{ a: @{start + 2 * i}@, b: @{start + 2 * i + 1}@ }}" for i in range(6)) + " }"
def pt_expr(start):
    return f"G2 {{ x: F2 {{ a: @{start}@, b: @{start + 1}@ }}, y: F2 {{ a: @{start + 2}@, b: @{start + 3}@ }} }}"
def flat12(f): return [s for p in f for s in p]
def flatpt(T): return [T[0][0], T[0][1], T[1][0], T[1][1]]

fns = []

c = Circ("mul12"); f = f12_in(c, "f"); g = f12_in(c, "g")
fns.append(emit(c, "f: F12, g: F12) -> F12", flat12(f12mul(c, f, g)), f12_expr(0)))

c = Circ("sq12"); f = f12_in(c, "f")
fns.append(emit(c, "f: F12) -> F12", flat12(f12sq(c, f)), f12_expr(0)))

c = Circ("frob12"); f = f12_in(c, "f")
fns.append(emit(c, "f: F12) -> F12", flat12(f12frob(c, f)), f12_expr(0)))

c = Circ("conj12"); f = f12_in(c, "f")
fns.append(emit(c, "f: F12) -> F12", flat12(f12conj(c, f)), f12_expr(0)))

# easy part of the final exponentiation: g = conj(f) / f; g * frob^2(g)
c = Circ("easy"); f = f12_in(c, "f")
g = f12mul(c, f12conj(c, f), f12inv(c, f))
fns.append(emit(c, "f: F12) -> F12", flat12(f12mul(c, f12frob(c, f12frob(c, g)), g)), f12_expr(0)))

# Miller loop: f <- f^2 * line, T <- 2T
c = Circ("miller_dbl"); f = f12_in(c, "f"); T = pt_in(c, "t"); xp = c.inp("xp"); yp = c.inp("yp")
T2, l = step_dbl(c, T, xp, yp)
fns.append(emit(c, "f: F12, t: G2, xp: u384, yp: u384) -> (F12, G2)",
                 flat12(f12mul(c, f12sq(c, f), l)) + flatpt(T2), f"({f12_expr(0)}, {pt_expr(12)})"))

# Miller loop: f <- f * line, T <- T + Q
c = Circ("miller_add"); f = f12_in(c, "f"); T = pt_in(c, "t"); Q = pt_in(c, "q"); xp = c.inp("xp"); yp = c.inp("yp")
T2, l = step_add(c, T, Q, xp, yp)
fns.append(emit(c, "f: F12, t: G2, q: G2, xp: u384, yp: u384) -> (F12, G2)",
                 flat12(f12mul(c, f, l)) + flatpt(T2), f"({f12_expr(0)}, {pt_expr(12)})"))

# pi(Q) and -pi^2(Q) on the twist
c = Circ("frob_pts"); Q = pt_in(c, "q")
def frob_pt(Q): return (f2mul(c, f2conj(c, Q[0]), f2const(c, GAMMA[2])), f2mul(c, f2conj(c, Q[1]), f2const(c, GAMMA[3])))
Q1 = frob_pt(Q); Q2 = frob_pt(Q1); Q2 = (Q2[0], f2neg(c, Q2[1]))
fns.append(emit(c, "q: G2) -> (G2, G2)", flatpt(Q1) + flatpt(Q2), f"({pt_expr(0)}, {pt_expr(4)})"))

# G2 doubling and addition (no line), for the subgroup check
c = Circ("g2_dbl"); T = pt_in(c, "t")
x, y = T
l = f2mul(c, f2scl(c, f2sq(c, x), c.const(3)), f2inv(c, f2add(c, y, y)))
x3 = f2sub(c, f2sub(c, f2sq(c, l), x), x)
fns.append(emit(c, "t: G2) -> G2", flatpt((x3, f2sub(c, f2mul(c, l, f2sub(c, x, x3)), y))), pt_expr(0)))
c = Circ("g2_add_distinct"); T = pt_in(c, "t"); Q = pt_in(c, "q")
l = f2mul(c, f2sub(c, Q[1], T[1]), f2inv(c, f2sub(c, Q[0], T[0])))
x3 = f2sub(c, f2sub(c, f2sq(c, l), T[0]), Q[0])
fns.append(emit(c, "t: G2, q: G2) -> G2", flatpt((x3, f2sub(c, f2mul(c, l, f2sub(c, T[0], x3)), T[1]))), pt_expr(0)))

# on-curve checks: y^2 - x^3 - 3 and y^2 - x^3 - b2 (zero iff on the curve)
c = Circ("g1_curve"); x = c.inp("x"); y = c.inp("y")
fns.append(emit(c, "x: u384, y: u384) -> u384", [sub(c, sub(c, mul(c, y, y), mul(c, mul(c, x, x), x)), c.const(3))], "@0@"))
c = Circ("g2_curve"); T = pt_in(c, "q")
x, y = T
d = f2sub(c, f2sub(c, f2sq(c, y), f2mul(c, f2sq(c, x), x)), f2const(c, B2))
fns.append(emit(c, "q: G2) -> (u384, u384)", [d[0], d[1]], "(@0@, @1@)"))

def limbs(v): return [(v >> (96 * i)) & ((1 << 96) - 1) for i in range(4)]

src = f'''//! alt_bn128 pairing check: precompile 0x08 (EIP-197).
//!
//! Input: k pairs of (G1 point, G2 point), 192 bytes each: x, y of the G1
//! point, then the G2 point as (x_im, x_re, y_im, y_re). Output: 32 bytes,
//! 1 if the product of the pairings is 1, else 0. Fails (None) when the
//! length is not a multiple of 192, a coordinate is not below P, a point is
//! not on its curve, or a G2 point is not in the order-r subgroup.
//!
//! Optimal ate pairing over Fp12 = Fp2[w]/(w^6 - xi), xi = 9 + u, with the
//! twist y^2 = x^3 + 3/xi (D-type, untwisted by (x w^2, y w^3)); affine
//! Miller loop over 6x + 2 with the two Frobenius lines, then the final
//! exponentiation (p^12 - 1)/r: easy part, then Scott et al.'s chain for the
//! hard part. The field arithmetic runs on Cairo's AddMod/MulMod builtins:
//! each heavy step (a Miller iteration, an Fp12 product, ...) is one
//! circuit. Generated by a script from a Python reference checked against
//! py_ecc (bilinearity, the exact final exponent, non-degeneracy), and tested
//! against revm (examples/Pairing.scenario). Do not edit by hand:
//! regenerate with scripts/pairing/gen.py.

use core::circuit::{{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_add, circuit_inverse, circuit_mul, circuit_sub, u384,
}};
use super::bytes::{{self, Bytes}};

const P: u256 = {hex(P)};
const R: u256 = {hex(R)};

fn modulus() -> CircuitModulus {{
    TryInto::<_, CircuitModulus>::try_into([{", ".join(hex(l) for l in limbs(P))}]).unwrap()
}}

fn u384_const(v: u256) -> u384 {{
    v.into()
}}

fn zero() -> u384 {{
    u384 {{ limb0: 0, limb1: 0, limb2: 0, limb3: 0 }}
}}

fn one() -> u384 {{
    u384 {{ limb0: 1, limb1: 0, limb2: 0, limb3: 0 }}
}}

#[derive(Copy, Drop, PartialEq)]
struct F2 {{
    a: u384,
    b: u384,
}}

#[derive(Copy, Drop, PartialEq)]
struct F12 {{
    c0: F2,
    c1: F2,
    c2: F2,
    c3: F2,
    c4: F2,
    c5: F2,
}}

/// A point on the twist (affine).
#[derive(Copy, Drop, PartialEq)]
struct G2 {{
    x: F2,
    y: F2,
}}

fn f2_zero() -> F2 {{
    F2 {{ a: zero(), b: zero() }}
}}

fn f12_one() -> F12 {{
    let z = f2_zero();
    F12 {{ c0: F2 {{ a: one(), b: zero() }}, c1: z, c2: z, c3: z, c4: z, c5: z }}
}}

{chr(10).join(fns)}

/// r * q is the point at infinity (q on the twist, not infinity).
#[inline(never)]
fn in_subgroup(q: G2) -> bool {{
    core::internal::revoke_ap_tracking();
    // Double-and-add over the bits of r after the leading one; acc is never
    // infinity before the last step, since q has order r or more.
    let mut acc = q;
    let mut bit: u256 = {hex(1 << (R.bit_length() - 2))};
    while bit != 0 {{
        if acc.y == f2_zero() {{
            // acc = k q has order 2, so q's order divides 2k: not r.
            return false;
        }}
        acc = g2_dbl(acc);
        if R & bit != 0 {{
            if acc.x == q.x {{
                // acc = -q (r q = infinity when this is the last bit) or q.
                return acc.y != q.y && bit == 1;
            }}
            acc = g2_add_distinct(acc, q);
        }}
        bit /= 2;
    }}
    false
}}

/// Bits of 6x + 2 after the leading one.
fn ate_bits() -> Span<u8> {{
    array![{", ".join(bin(ATE)[3:])}].span()
}}

/// Bits of x after the leading one.
fn x_bits() -> Span<u8> {{
    array![{", ".join(bin(X)[3:])}].span()
}}

/// The Miller loop of (q, P). For q of order r the loop
/// never meets t = +-q, so every line is a proper chord or tangent.
#[inline(never)]
fn miller(q: G2, xp: u384, yp: u384) -> F12 {{
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut t = q;
    for bit in ate_bits() {{
        let (f2, t2) = miller_dbl(f, t, xp, yp);
        f = f2;
        t = t2;
        if *bit == 1 {{
            let (f3, t3) = miller_add(f, t, q, xp, yp);
            f = f3;
            t = t3;
        }}
    }}
    let (q1, q2) = frob_pts(q);
    let (f, t) = miller_add(f, t, q1, xp, yp);
    let (f, _) = miller_add(f, t, q2, xp, yp);
    f
}}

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
    let t0 = mul12(mul12(sq12(y6), y4), y5);
    let t1 = mul12(mul12(y3, y5), t0);
    let t0 = mul12(t0, y2);
    let t1 = sq12(mul12(sq12(t1), t0));
    let t0 = mul12(t1, y1);
    let t1 = mul12(t1, y0);
    mul12(sq12(t0), t1)
}}

fn word(input: @Bytes, k: u32) -> u256 {{
    bytes::load(input, (32 * k).into())
}}

/// ecPairing: None for malformed input (the call then fails).
pub fn pairing(input: @Bytes) -> Option<Bytes> {{
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len % 192 != 0 {{
        return None;
    }}
    let mut f = f12_one();
    let mut any = false;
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
        let q = G2 {{ x: F2 {{ a: x2a.into(), b: x2b.into() }}, y: F2 {{ a: y2a.into(), b: y2b.into() }} }};
        let p_inf = x1 == 0 && y1 == 0;
        if !p_inf && g1_curve(xp, yp) != zero() {{
            return None;
        }}
        let q_inf = x2a == 0 && x2b == 0 && y2a == 0 && y2b == 0;
        if !q_inf {{
            if g2_curve(q) != (zero(), zero()) || !in_subgroup(q) {{
                return None;
            }}
        }}
        if p_inf || q_inf {{
            continue;
        }}
        f = mul12(f, miller(q, xp, yp));
        any = true;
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
