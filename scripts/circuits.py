"""Symbolic Fp arithmetic emitted as Cairo circuits (core::circuit, the
AddMod/MulMod builtins). Shared by the bn254 and bls12-381 generators
(scripts/pairing, scripts/bls).

A `Circ` records gates over named symbols; `emit` turns it into one Cairo
function whose body evaluates the circuit once. Fp2 = Fp[u]/(u^2 + 1) and
Fp12 = Fp2[w]/(w^6 - xi) are lists of symbols; `xi` is given as (a, b) =
a + b u, with small a, b.
"""


class Circ:
    def __init__(self, name, p):
        self.name, self.p = name, p
        self.inputs, self.lines, self.n, self.consts = [], [], 0, {}

    def inp(self, expr):
        """A circuit input whose value is the Cairo u384 expression `expr`."""
        self.inputs.append(expr)
        return f"in{len(self.inputs) - 1}"

    def const(self, v):
        v %= self.p
        if v not in self.consts:
            l = limbs(v)
            self.consts[v] = self.inp(f"u384 {{ limb0: {l[0]:#x}, limb1: {l[1]:#x}, limb2: {l[2]:#x}, limb3: {l[3]:#x} }}")
        return self.consts[v]

    def gate(self, op, *args):
        g = f"g{self.n}"
        self.n += 1
        self.lines.append(f"    let {g} = {op}({', '.join(args)});")
        return g


def add(c, a, b): return c.gate("circuit_add", a, b)
def sub(c, a, b): return c.gate("circuit_sub", a, b)
def mul(c, a, b): return c.gate("circuit_mul", a, b)
def inv(c, a): return c.gate("circuit_inverse", a)
def neg(c, a): return sub(c, c.const(0), a)


ONE = "one"  # a known 1 coefficient (mul_sparse)


class Tower:
    """Fp2 and Fp12 operations for a given xi."""

    def __init__(self, xi, gamma):
        self.xi, self.gamma = xi, gamma

    # Fp2
    def add(self, c, x, y): return (add(c, x[0], y[0]), add(c, x[1], y[1]))
    def sub(self, c, x, y): return (sub(c, x[0], y[0]), sub(c, x[1], y[1]))
    def neg(self, c, x): return (neg(c, x[0]), neg(c, x[1]))
    def mul(self, c, x, y):
        # Schoolbook (4 MulMod + 2 AddMod) rather than Karatsuba (3 + 5):
        # an AddMod gate costs more than half a MulMod gate (both also pay
        # for their output's 4 RangeCheck96 cells), so this is cheaper.
        return (sub(c, mul(c, x[0], y[0]), mul(c, x[1], y[1])), add(c, mul(c, x[0], y[1]), mul(c, x[1], y[0])))
    def sq(self, c, x):
        a, b = x
        ab = mul(c, a, b)
        return (mul(c, add(c, a, b), sub(c, a, b)), add(c, ab, ab))
    def scl(self, c, x, k): return (mul(c, x[0], k), mul(c, x[1], k))
    def conj(self, c, x): return (x[0], neg(c, x[1]))
    def mulxi(self, c, x):
        a, b = self.xi  # (x0 + x1 u)(a + b u) = (a x0 - b x1) + (b x0 + a x1) u
        def k(v, s): return s if v == 1 else mul(c, c.const(v), s)
        return (sub(c, k(a, x[0]), k(b, x[1])), add(c, k(b, x[0]), k(a, x[1])))
    def inv(self, c, x):
        n = add(c, mul(c, x[0], x[0]), mul(c, x[1], x[1]))
        i = inv(c, n)
        return (mul(c, x[0], i), neg(c, mul(c, x[1], i)))
    def const(self, c, v): return (c.const(v[0]), c.const(v[1]))

    # Fp12: 6 Fp2 coefficients of w^i (None = known zero). Dense products
    # go through Fp6 = Fp2[v]/(v^3 - xi), v = w^2: f = A + B w with
    # A = (f0, f2, f4), B = (f1, f3, f5), and Karatsuba at both levels
    # (3 Fp6 products of 6 Fp2 products each: 72 Fp products instead of 144;
    # the extra additions cost less than the products they save).
    def _split(self, f): return (f[0], f[2], f[4]), (f[1], f[3], f[5])
    def _merge(self, a, b): return [a[0], b[0], a[1], b[1], a[2], b[2]]
    def add6(self, c, a, b): return tuple(self.add(c, x, y) for x, y in zip(a, b))
    def sub6(self, c, a, b): return tuple(self.sub(c, x, y) for x, y in zip(a, b))
    def mulv6(self, c, a): return (self.mulxi(c, a[2]), a[0], a[1])
    def mul6(self, c, a, b):
        v0, v1, v2 = self.mul(c, a[0], b[0]), self.mul(c, a[1], b[1]), self.mul(c, a[2], b[2])
        t0 = self.sub(c, self.sub(c, self.mul(c, self.add(c, a[1], a[2]), self.add(c, b[1], b[2])), v1), v2)
        t1 = self.sub(c, self.sub(c, self.mul(c, self.add(c, a[0], a[1]), self.add(c, b[0], b[1])), v0), v1)
        t2 = self.sub(c, self.mul(c, self.add(c, a[0], a[2]), self.add(c, b[0], b[2])), v0)
        return (self.add(c, v0, self.mulxi(c, t0)), self.add(c, t1, self.mulxi(c, v2)), self.sub(c, self.add(c, t2, v1), v2))
    def mul12(self, c, f, g):
        if None not in f and None not in g:
            (a, b), (d, e) = self._split(f), self._split(g)
            ad, be = self.mul6(c, a, d), self.mul6(c, b, e)
            s = self.mul6(c, self.add6(c, a, b), self.add6(c, d, e))
            return self._merge(self.add6(c, ad, self.mulv6(c, be)), self.sub6(c, self.sub6(c, s, ad), be))
        acc = [None] * 11
        for i in range(6):
            if f[i] is None: continue
            for j in range(6):
                if g[j] is None: continue
                t = self.mul(c, f[i], g[j])
                acc[i + j] = t if acc[i + j] is None else self.add(c, acc[i + j], t)
        return self._reduce(c, acc)
    def sq12(self, c, f):
        """Complex squaring: (A + B w)^2 = ((A + B)(A + v B) - AB - v AB) + 2 AB w."""
        a, b = self._split(f)
        ab = self.mul6(c, a, b)
        t = self.mul6(c, self.add6(c, a, b), self.add6(c, a, self.mulv6(c, b)))
        return self._merge(self.sub6(c, self.sub6(c, t, ab), self.mulv6(c, ab)), self.add6(c, ab, ab))
    def _reduce(self, c, acc):
        out = acc[:6]
        for k in range(6, 11):
            if acc[k] is None: continue
            t = self.mulxi(c, acc[k])
            out[k - 6] = t if out[k - 6] is None else self.add(c, out[k - 6], t)
        return [o if o is not None else (c.const(0), c.const(0)) for o in out]
    def mul_sparse(self, c, f, terms):
        """f * sum(v w^k) for terms [(k, v)], v an Fp2 symbol pair or ONE (1)."""
        acc = [None] * 11
        for k, v in terms:
            for i in range(6):
                t = f[i] if v is ONE else self.mul(c, f[i], v)
                acc[i + k] = t if acc[i + k] is None else self.add(c, acc[i + k], t)
        return self._reduce(c, acc)

    # Cyclotomic squaring (Granger-Scott): for f with f^(p^6 + 1) = 1, as
    # A + B w + C w^2 over Fp4 = Fp2[s]/(s^2 - xi), s = w^3:
    # f^2 = (3A^2 - 2 conj A) + (3 s C^2 + 2 conj B) w + (3B^2 - 2 conj C) w^2.
    def _sq4(self, c, a0, a1):
        """(a0 + a1 s)^2 = (a0^2 + xi a1^2) + 2 a0 a1 s (2 a0 a1 as a product
        doubled: 4 MulMod + 4 AddMod, cheaper than (a0 + a1)^2 - a0^2 - a1^2)."""
        t0, t1 = self.sq(c, a0), self.sq(c, a1)
        t2 = self.mul(c, a0, a1)
        return self.add(c, t0, self.mulxi(c, t1)), self.add(c, t2, t2)
    def _three_minus_two(self, c, x, a):
        """3x - 2a."""
        d = self.sub(c, x, a)
        return self.add(c, self.add(c, d, d), x)
    def _three_plus_two(self, c, x, a):
        """3x + 2a."""
        d = self.add(c, x, a)
        return self.add(c, self.add(c, d, d), x)
    def cyc_sq(self, c, f):
        A = self._sq4(c, f[0], f[3])
        B = self._sq4(c, f[1], f[4])
        C = self._sq4(c, f[2], f[5])
        sC = (self.mulxi(c, C[1]), C[0])
        return [self._three_minus_two(c, A[0], f[0]), self._three_plus_two(c, sC[0], f[1]), self._three_minus_two(c, B[0], f[2]),
                self._three_plus_two(c, A[1], f[3]), self._three_minus_two(c, sC[1], f[4]), self._three_plus_two(c, B[1], f[5])]

    # Karabina's compressed cyclotomic squaring ("Squaring in cyclotomic
    # subgroups", 2013): g = (f2, f4, f1, f5) determines f in the cyclotomic
    # subgroup; ksq squares the compressed form (12 MulMod instead of
    # Granger-Scott's 18), kdec recovers f (one Fp2 inverse of 4 f1: the
    # circuit has no value when f1 = 0, and the caller falls back).
    def ksq(self, c, g):
        g1, g2, g3, g5 = g
        def dbl(x): return self.add(c, x, x)
        t0, t1, t2, tb = self.sq(c, g1), self.sq(c, g5), self.sq(c, g3), self.sq(c, g2)
        t5 = dbl(self.mul(c, g1, g5))
        t6 = self.mulxi(c, t5)
        z3 = self.add(c, dbl(self.add(c, t6, g3)), t6)
        u = self.add(c, t0, self.mulxi(c, t1))
        z2 = self.add(c, dbl(self.sub(c, u, g2)), u)
        v = self.add(c, t2, self.mulxi(c, tb))
        z1 = self.add(c, dbl(self.sub(c, v, g1)), v)
        w = dbl(self.mul(c, g2, g3))
        z5 = self.add(c, dbl(self.add(c, w, g5)), w)
        return (z1, z2, z3, z5)
    def kdec(self, c, g):
        g1, g2, g3, g5 = g
        def dbl(x): return self.add(c, x, x)
        t0 = self.sq(c, g1)
        num = self.add(c, self.mulxi(c, self.sq(c, g5)), self.add(c, dbl(self.sub(c, t0, g2)), t0))
        g4 = self.mul(c, num, self.inv(c, dbl(dbl(g3))))
        t1 = self.mul(c, g2, g1)
        t2 = self.sub(c, dbl(self.sub(c, self.sq(c, g4), t1)), t1)
        g0 = self.mulxi(c, self.add(c, t2, self.mul(c, g3, g5)))
        g0 = (add(c, g0[0], c.const(1)), g0[1])
        return [g0, g3, g1, g4, g2, g5]

    def conj12(self, c, f): return [f[i] if i % 2 == 0 else self.neg(c, f[i]) for i in range(6)]
    def frob12(self, c, f):
        return [self.conj(c, f[0])] + [self.mul(c, self.conj(c, f[i]), self.const(c, self.gamma[i])) for i in range(1, 6)]
    def inv6(self, c, a0, a1, a2):
        t0 = self.sub(c, self.mul(c, a0, a0), self.mulxi(c, self.mul(c, a1, a2)))
        t1 = self.sub(c, self.mulxi(c, self.mul(c, a2, a2)), self.mul(c, a0, a1))
        t2 = self.sub(c, self.mul(c, a1, a1), self.mul(c, a0, a2))
        d = self.add(c, self.mul(c, a0, t0), self.mulxi(c, self.add(c, self.mul(c, a2, t1), self.mul(c, a1, t2))))
        di = self.inv(c, d)
        return self.mul(c, t0, di), self.mul(c, t1, di), self.mul(c, t2, di)
    def inv12(self, c, f):
        cj = self.conj12(c, f)
        nn = self.mul12(c, f, cj)
        i0, i2, i4 = self.inv6(c, nn[0], nn[2], nn[4])
        return self.mul12(c, cj, [i0, None, i2, None, i4, None])
    def easy(self, c, f):
        """f^((p^6 - 1)(p^2 + 1))."""
        g = self.mul12(c, self.conj12(c, f), self.inv12(c, f))
        return self.mul12(c, self.frob12(c, self.frob12(c, g)), g)

    # affine point arithmetic over Fp2 (G2) and, with `fp=True`, over Fp (G1)
    def chord(self, c, T, Q):
        l = self.mul(c, self.sub(c, Q[1], T[1]), self.inv(c, self.sub(c, Q[0], T[0])))
        x3 = self.sub(c, self.sub(c, self.sq(c, l), T[0]), Q[0])
        return l, (x3, self.sub(c, self.mul(c, l, self.sub(c, T[0], x3)), T[1]))
    def tangent(self, c, T):
        x, y = T
        l = self.mul(c, self.scl(c, self.sq(c, x), c.const(3)), self.inv(c, self.add(c, y, y)))
        x3 = self.sub(c, self.sub(c, self.sq(c, l), x), x)
        return l, (x3, self.sub(c, self.mul(c, l, self.sub(c, x, x3)), y))


def fp_chord(c, T, Q):
    l = mul(c, sub(c, Q[1], T[1]), inv(c, sub(c, Q[0], T[0])))
    x3 = sub(c, sub(c, mul(c, l, l), T[0]), Q[0])
    return (x3, sub(c, mul(c, l, sub(c, T[0], x3)), T[1]))


def fp_tangent(c, T):
    x, y = T
    l = mul(c, mul(c, c.const(3), mul(c, x, x)), inv(c, add(c, y, y)))
    x3 = sub(c, sub(c, mul(c, l, l), x), x)
    return (x3, sub(c, mul(c, l, sub(c, x, x3)), y))


# ---------------------------------------------------------------- emission
def f12_in(c, v): return [(c.inp(f"{v}.c{i}.a"), c.inp(f"{v}.c{i}.b")) for i in range(6)]
def f2_in(c, v): return (c.inp(f"{v}.a"), c.inp(f"{v}.b"))
def g2_in(c, v): return (f2_in(c, f"{v}.x"), f2_in(c, f"{v}.y"))
def g1_in(c, v): return (c.inp(f"{v}.x"), c.inp(f"{v}.y"))
def flat12(f): return [s for p in f for s in p]
def flat_g2(T): return [T[0][0], T[0][1], T[1][0], T[1][1]]


def f12_expr(start):
    return "BoxTrait::new(F12V { " + ", ".join(f"c{i}: F2 {{ a: @{start + 2 * i}@, b: @{start + 2 * i + 1}@ }}" for i in range(6)) + " })"


def g2_expr(start):
    return f"mk_g2(F2 {{ a: @{start}@, b: @{start + 1}@ }}, F2 {{ a: @{start + 2}@, b: @{start + 3}@ }})"


def g1_expr(start): return f"G1 {{ x: @{start}@, y: @{start + 1}@ }}"


BOXED = ("F12", "G2", "K4")  # Cairo types passed as Box<...V>


def k4_in(c, v): return tuple(f2_in(c, f"{v}.{n}") for n in ("g1", "g2", "g3", "g5"))


def k4_expr(start):
    return "BoxTrait::new(K4V { " + ", ".join(
        f"{n}: F2 {{ a: @{start + 2 * i}@, b: @{start + 2 * i + 1}@ }}" for i, n in enumerate(("g1", "g2", "g3", "g5"))) + " })"


def emit(c, sig, outs, build, fallible=False):
    """One Cairo function `fn {name}({sig}` evaluating the circuit; `outs` are
    the output symbols and `build` a Cairo expression over @0@, @1@, ...
    With `fallible`, the function returns an Option of its declared type:
    None when an inverse gate meets zero (the circuit has no value)."""
    seen = {}
    names = []
    for s in outs:
        if s not in seen:
            seen[s] = f"o{len(seen)}"
        names.append(seen[s])
    if fallible:
        args, ret = sig.rsplit(") -> ", 1)
        sig = f"{args}) -> Option<{ret}>"
    body = ["#[inline(never)]", f"fn {c.name}({sig} {{", "    core::internal::revoke_ap_tracking();"]
    body += [f"    let {a.split(':')[0].strip()} = {a.split(':')[0].strip()}.unbox();"
             for a in sig.rsplit(") -> ", 1)[0].split(",") if a.strip().split(":")[-1].strip() in BOXED]
    body += [f"    let in{i} = CircuitElement::<CircuitInput<{i}>> {{}};" for i in range(len(c.inputs))]
    body += c.lines
    uniq = list(seen)
    body.append("    let outputs = (" + ", ".join(uniq) + ("," if len(uniq) == 1 else "") + ")")
    body.append("        .new_inputs()")
    body += [f"        .next({e})" for e in c.inputs]
    if fallible:
        body += ["        .done()", "        .eval(modulus());", "    let outputs = match outputs {",
                 "        Result::Ok(o) => o,", "        Result::Err(_) => { return None; },", "    };"]
        build = f"Some({build})"
    else:
        body += ["        .done()", "        .eval(modulus())", "        .unwrap();"]
    body += [f"    let {nm} = outputs.get_output({s});" for s, nm in seen.items()]
    for i, nm in reversed(list(enumerate(names))):
        build = build.replace(f"@{i}@", nm)
    body += [f"    {build}", "}"]
    return "\n".join(body)


def limbs(v): return [(v >> (96 * i)) & ((1 << 96) - 1) for i in range(4)]


PRELUDE = '''use core::circuit::{{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_add, circuit_inverse, circuit_mul, circuit_sub, u384,
}};

fn modulus() -> CircuitModulus {{
    TryInto::<_, CircuitModulus>::try_into([{limbs}]).unwrap()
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
struct F12V {{
    c0: F2,
    c1: F2,
    c2: F2,
    c3: F2,
    c4: F2,
    c5: F2,
}}

/// Fp12 values travel boxed: a call passes one pointer, not 48 felts,
/// which keeps the glue code (and the class) small.
type F12 = Box<F12V>;

/// A point on the twist (affine), boxed like F12.
#[derive(Copy, Drop, PartialEq)]
struct G2V {{
    x: F2,
    y: F2,
}}

type G2 = Box<G2V>;

fn mk_g2(x: F2, y: F2) -> G2 {{
    BoxTrait::new(G2V {{ x, y }})
}}

fn f2_zero() -> F2 {{
    F2 {{ a: zero(), b: zero() }}
}}

fn f12_one() -> F12 {{
    let z = f2_zero();
    BoxTrait::new(F12V {{ c0: F2 {{ a: one(), b: zero() }}, c1: z, c2: z, c3: z, c4: z, c5: z }})
}}
'''


def prelude(p): return PRELUDE.format(limbs=", ".join(hex(l) for l in limbs(p)))
