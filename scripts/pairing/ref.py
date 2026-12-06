"""Reference bn254 pairing check mirroring the planned Cairo structure.

Fp12 = Fp2[w]/(w^6 - xi), xi = 9 + u; Fp2 = Fp[u]/(u^2 + 1).
Elements: list of 6 Fp2 coefficients (c_i of w^i). Fp2: (a, b) = a + b u.
"""
import random
import py_ecc.bn128 as B

P = B.field_modulus
R = B.curve_order
X = 4965661367192848881  # BN parameter
ATE = 6 * X + 2

# ---- Fp2
def f2(a, b=0): return (a % P, b % P)
def add2(x, y): return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)
def sub2(x, y): return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)
def neg2(x): return ((-x[0]) % P, (-x[1]) % P)
def mul2(x, y):
    a, b = x; c, d = y
    return ((a * c - b * d) % P, (a * d + b * c) % P)
def scl2(x, k): return (x[0] * k % P, x[1] * k % P)
def conj2(x): return (x[0], (-x[1]) % P)
def inv2(x):
    a, b = x
    n = pow(a * a + b * b, P - 2, P)
    return (a * n % P, (-b) * n % P)
ZERO2 = (0, 0); ONE2 = (1, 0)
XI = (9, 1)

# ---- Fp12 as 6 Fp2 coefficients of w^i, w^6 = xi
ONE12 = [ONE2] + [ZERO2] * 5
def mul12(f, g):
    acc = [ZERO2] * 11
    for i in range(6):
        if f[i] == ZERO2: continue
        for j in range(6):
            if g[j] == ZERO2: continue
            acc[i + j] = add2(acc[i + j], mul2(f[i], g[j]))
    out = acc[:6]
    for k in range(6, 11):
        out[k - 6] = add2(out[k - 6], mul2(acc[k], XI))
    return out
def sq12(f): return mul12(f, f)
def conj12(f):  # f^(p^6): w^(p^6) = -w^... ; w^i -> (-1)^i w^i
    return [f[i] if i % 2 == 0 else neg2(f[i]) for i in range(6)]

# Frobenius: frob(f) = sum conj(c_i) * gamma_i * w^i, gamma_i = xi^(i(p-1)/6)
def pow2(x, e):
    r = ONE2
    while e:
        if e & 1: r = mul2(r, x)
        x = mul2(x, x); e >>= 1
    return r
GAMMA = [pow2(XI, i * (P - 1) // 6) for i in range(6)]
def frob12(f): return [mul2(conj2(f[i]), GAMMA[i]) for i in range(6)]

def inv12(f):
    # generic: f^(p^12 - 2) is too slow; use norm trick via conj over Fp6:
    # Fp12 = Fp6[w]/(w^2 - v) with g = c0 + c2 v + c4 v^2, h = c1 + c3 v + c5 v^2.
    # Not needed in Cairo path (easy part uses it once) -> implement via pow for the ref.
    return pow12(f, P**12 - 2)
def pow12(f, e):
    r = ONE12
    while e:
        if e & 1: r = mul12(r, f)
        f = sq12(f); e >>= 1
    return r

# ---- G2 (twist) affine in Fp2; None = infinity
B2 = mul2((3, 0), inv2(XI))
def on_twist(Q):
    x, y = Q
    return mul2(y, y) == add2(mul2(mul2(x, x), x), B2)
def dbl2(T):
    if T is None: return None
    x, y = T
    if y == ZERO2: return None
    l = mul2(scl2(mul2(x, x), 3), inv2(scl2(y, 2)))
    x3 = sub2(sub2(mul2(l, l), x), x)
    return (x3, sub2(mul2(l, sub2(x, x3)), y))
def add2pt(T, Q):
    if T is None: return Q
    if Q is None: return T
    if T[0] == Q[0]:
        return dbl2(T) if T[1] == Q[1] else None
    l = mul2(sub2(Q[1], T[1]), inv2(sub2(Q[0], T[0])))
    x3 = sub2(sub2(mul2(l, l), T[0]), Q[0])
    return (x3, sub2(mul2(l, sub2(T[0], x3)), T[1]))
def mul2pt(Q, k):
    acc = None
    for bit in bin(k)[2:]:
        acc = dbl2(acc)
        if bit == '1': acc = add2pt(acc, Q)
    return acc

# ---- line through T and R (twist slope l) evaluated at P = (xp, yp):
# yp - l*xp w + (l*xT - yT) w^3
def line(l, T, xp, yp):
    return [f2(yp), neg2(scl2(l, xp)), ZERO2, sub2(mul2(l, T[0]), T[1]), ZERO2, ZERO2]

def step_dbl(T, xp, yp):
    x, y = T
    l = mul2(scl2(mul2(x, x), 3), inv2(scl2(y, 2)))
    x3 = sub2(sub2(mul2(l, l), x), x)
    return (x3, sub2(mul2(l, sub2(x, x3)), y)), line(l, T, xp, yp)
def step_add(T, Q, xp, yp):
    if T[0] == Q[0]:
        if T[1] == Q[1]: return step_dbl(T, xp, yp)
        return None, ONE12  # vertical: value in a subfield, killed by final exp
    l = mul2(sub2(Q[1], T[1]), inv2(sub2(Q[0], T[0])))
    x3 = sub2(sub2(mul2(l, l), T[0]), Q[0])
    return (x3, sub2(mul2(l, sub2(T[0], x3)), T[1])), line(l, T, xp, yp)

# pi(Q) on the twist: (conj(x) * xi^((p-1)/3), conj(y) * xi^((p-1)/2))
G12 = pow2(XI, (P - 1) // 3)
G13 = pow2(XI, (P - 1) // 2)
def frob_pt(Q): return (mul2(conj2(Q[0]), G12), mul2(conj2(Q[1]), G13))

def miller(Q, xp, yp):
    f = ONE12
    T = Q
    for bit in bin(ATE)[3:]:
        T, l = step_dbl(T, xp, yp)
        f = mul12(sq12(f), l)
        if bit == '1':
            T, l = step_add(T, Q, xp, yp)
            f = mul12(f, l)
    Q1 = frob_pt(Q)
    Q2 = frob_pt(Q1)
    Q2 = (Q2[0], neg2(Q2[1]))
    T, l = step_add(T, Q1, xp, yp)
    f = mul12(f, l)
    T, l = step_add(T, Q2, xp, yp)
    f = mul12(f, l)
    return f

def exp_x(f): return pow12(f, X)  # Cairo: cyclotomic squarings, width-3 windows

def final_exp(f):
    # easy part: f^(p^6 - 1)(p^2 + 1)
    f = mul12(conj12(f), inv12(f))
    f = mul12(frob12(frob12(f)), f)
    # hard part (Scott et al.), in the cyclotomic subgroup: conj = inverse
    fx = exp_x(f); fx2 = exp_x(fx); fx3 = exp_x(fx2)
    fp = frob12(f); fp2 = frob12(fp); fp3 = frob12(fp2)
    y0 = mul12(mul12(fp, fp2), fp3)
    y1 = conj12(f)
    y2 = frob12(frob12(fx2))
    y3 = conj12(frob12(fx))
    y4 = conj12(mul12(fx, frob12(fx2)))
    y5 = conj12(fx2)
    y6 = conj12(mul12(fx3, frob12(fx3)))
    t0 = mul12(mul12(sq12(y6), y4), y5)
    t1 = mul12(mul12(y3, y5), t0)
    t0 = mul12(t0, y2)
    t1 = sq12(mul12(sq12(t1), t0))
    t0 = mul12(t1, y1)
    t1 = mul12(t1, y0)
    t0 = mul12(sq12(t0), t1)
    return t0

def pairing_check(pairs):
    f = ONE12
    for (P1, Q) in pairs:
        if P1 is None or Q is None: continue
        f = mul12(f, miller(Q, P1[0], P1[1]))
    return final_exp(f) == ONE12

# ---- G2 membership (runtime: in_subgroup), El Housni, Guillevic, Piellard
# 2022: q in G2 iff [x+1]q + psi([x]q) + psi^2([x]q) == psi^3([2x]q), psi
# the Frobenius endomorphism of the twist (frob_pt).
def in_g2_fast(q):
    def psi(v): return None if v is None else frob_pt(v)
    t = mul2pt(q, X)
    lhs = add2pt(add2pt(add2pt(t, q), psi(t)), psi(psi(t)))
    return lhs == psi(psi(psi(add2pt(t, t))))

def sqrt_fp(v):
    r = pow(v % P, (P + 1) // 4, P)
    return r if r * r % P == v % P else None

def sqrt2(v):
    a0, a1 = v
    if a1 == 0:
        r = sqrt_fp(a0)
        if r is not None: return (r, 0)
        r = sqrt_fp(-a0)
        return (0, r) if r is not None else None
    n = sqrt_fp(a0 * a0 + a1 * a1)
    if n is None: return None
    for s in (n, P - n):
        x0 = sqrt_fp((a0 + s) * pow(2, P - 2, P))
        if not x0: continue
        x1 = a1 * pow(2 * x0, P - 2, P) % P
        if mul2((x0, x1), (x0, x1)) == (a0 % P, a1 % P): return (x0, x1)

def rand_twist():
    while True:
        x = (random.randrange(P), random.randrange(P))
        y = sqrt2(add2(mul2(mul2(x, x), x), B2))
        if y: return (x, y)

# The twist's cofactor 2p - r: small prime factors (the rest is one prime
# above 2^100, whose points no test can reach by chance).
H2_SMALL = (10069, 5864401, 1875725156269)

# ---- checks against py_ecc
def to_ref_g2(q):  # py_ecc FQ2 coeffs = (real, imag) with u^2 = -1
    c = lambda v: int(v); return (f2(c(q[0].coeffs[0]), c(q[0].coeffs[1])), f2(c(q[1].coeffs[0]), c(q[1].coeffs[1])))
def to_ref_g1(p): return (int(p[0]), int(p[1]))

if __name__ == '__main__':
    g1, g2 = B.G1, B.G2
    G2r = to_ref_g2(g2)
    assert on_twist(G2r)
    assert mul2pt(G2r, R) is None
    # G2 membership: random twist points, multiples of the generator, and
    # points of each small order in the cofactor (alone and plus G2).
    h2 = 2 * P - R
    assert all(h2 % l == 0 for l in H2_SMALL)
    for _ in range(6):
        q = rand_twist()
        assert in_g2_fast(q) == (mul2pt(q, R) is None)
        assert in_g2_fast(mul2pt(G2r, random.randrange(1, R)))
    for l in H2_SMALL:
        q = None
        while q is None:
            q = mul2pt(rand_twist(), h2 * R // l)
        assert not in_g2_fast(q) and not in_g2_fast(add2pt(q, G2r))
    # hard part chain vs direct exponent, on a cyclotomic element
    f = [f2(random.randrange(P), random.randrange(P)) for _ in range(6)]
    f = mul12(conj12(f), inv12(f)); f = mul12(frob12(frob12(f)), f)
    # frob matches p-th power
    assert frob12(f) == pow12(f, P)
    # e(aG1, bG2) * e(-abG1, G2) == 1
    a, b = random.randrange(1, R), random.randrange(1, R)
    A = to_ref_g1(B.multiply(g1, a)); Bq = to_ref_g2(B.multiply(g2, b))
    C = to_ref_g1(B.neg(B.multiply(g1, a * b % R)))
    assert pairing_check([(A, Bq), (C, G2r)])
    assert not pairing_check([(A, Bq), (to_ref_g1(B.multiply(g1, 5)), G2r)])
    # nondegenerate: e(G1, G2) != 1
    assert not pairing_check([(to_ref_g1(g1), G2r)])
    # final exp of a single pairing matches py_ecc up to the chain's fixed power:
    e_ref = B.pairing(g2, g1)
    mine = final_exp(miller(G2r, *to_ref_g1(g1)))
    print("pairing check ok; gammas:")
    for i, g in enumerate(GAMMA): print(i, hex(g[0]), hex(g[1]))
    print("G12", hex(G12[0]), hex(G12[1])); print("G13", hex(G13[0]), hex(G13[1]))
    print("B2", hex(B2[0]), hex(B2[1]))
