"""BLS12-381 reference for the Cairo runtime (rt/bls.cairo), checked against
py_ecc.bls12_381. Same structure as scripts/pairing/ref.py (bn254):

Fp2 = Fp[u]/(u^2 + 1), Fp12 = Fp2[w]/(w^6 - xi) with xi = 1 + u.
E: y^2 = x^3 + 4. Twist E': y^2 = x^3 + 4 xi (M-type), untwisted by
(x / w^2, y / w^3). Lines are scaled by w^3 (an Fp4 factor, killed by the
final exponentiation): (l x_T - y_T) + (-l x_P) w^2 + y_P w^3.

    uv run --with py_ecc scripts/bls/ref.py
"""
import random

import py_ecc.bls12_381 as B

P = B.field_modulus
R = B.curve_order
X = -0xD201000000010000  # BLS parameter (negative)
XA = -X

# ---- Fp2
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
XI = (1, 1)
def mulxi(x): return mul2(x, XI)

# ---- Fp12
ONE12 = [ONE2] + [ZERO2] * 5
def mul12(f, g):
    acc = [ZERO2] * 11
    for i in range(6):
        for j in range(6):
            acc[i + j] = add2(acc[i + j], mul2(f[i], g[j]))
    out = acc[:6]
    for k in range(6, 11):
        out[k - 6] = add2(out[k - 6], mulxi(acc[k]))
    return out
def sq12(f): return mul12(f, f)
def conj12(f): return [f[i] if i % 2 == 0 else neg2(f[i]) for i in range(6)]
def pow2(x, e):
    r = ONE2
    while e:
        if e & 1: r = mul2(r, x)
        x = mul2(x, x); e >>= 1
    return r
GAMMA = [pow2(XI, i * (P - 1) // 6) for i in range(6)]
def frob12(f): return [mul2(conj2(f[i]), GAMMA[i]) for i in range(6)]
def pow12(f, e):
    r = ONE12
    while e:
        if e & 1: r = mul12(r, f)
        f = sq12(f); e >>= 1
    return r
def inv12(f): return pow12(f, P ** 12 - 2)

# ---- curves (affine; None = infinity). G1 over Fp as ints, G2 over Fp2.
B1 = 4
B2 = mul2((4, 0), XI)
def on_g1(p): x, y = p; return (y * y - x * x * x - B1) % P == 0
def on_g2(q): x, y = q; return sub2(mul2(y, y), add2(mul2(mul2(x, x), x), B2)) == ZERO2

def g1_add(p, q):
    if p is None: return q
    if q is None: return p
    if p[0] == q[0]:
        if p[1] != q[1] or p[1] == 0: return None
        l = 3 * p[0] * p[0] * pow(2 * p[1], P - 2, P) % P
    else:
        l = (q[1] - p[1]) * pow(q[0] - p[0], P - 2, P) % P
    x3 = (l * l - p[0] - q[0]) % P
    return (x3, (l * (p[0] - x3) - p[1]) % P)
def g1_mul(p, k):
    acc = None
    for bit in bin(k)[2:]:
        acc = g1_add(acc, acc)
        if bit == '1': acc = g1_add(acc, p)
    return acc
def g2_add(p, q):
    if p is None: return q
    if q is None: return p
    if p[0] == q[0]:
        if p[1] != q[1] or p[1] == ZERO2: return None
        l = mul2(scl2(mul2(p[0], p[0]), 3), inv2(scl2(p[1], 2)))
    else:
        l = mul2(sub2(q[1], p[1]), inv2(sub2(q[0], p[0])))
    x3 = sub2(sub2(mul2(l, l), p[0]), q[0])
    return (x3, sub2(mul2(l, sub2(p[0], x3)), p[1]))
def g2_mul(q, k):
    acc = None
    for bit in bin(k)[2:]:
        acc = g2_add(acc, acc)
        if bit == '1': acc = g2_add(acc, q)
    return acc

# ---- Miller loop over |x| (x < 0: the result is the inverse pairing's
# Miller value up to the final exponentiation; for a product check against 1
# that is equivalent, so no conjugation)
def line(l, T, xp, yp):
    return [sub2(mul2(l, T[0]), T[1]), ZERO2, neg2(scl2(l, xp)), (yp, 0), ZERO2, ZERO2]
def step_dbl(T, xp, yp):
    x, y = T
    l = mul2(scl2(mul2(x, x), 3), inv2(scl2(y, 2)))
    x3 = sub2(sub2(mul2(l, l), x), x)
    return (x3, sub2(mul2(l, sub2(x, x3)), y)), line(l, T, xp, yp)
def step_add(T, Q, xp, yp):
    l = mul2(sub2(Q[1], T[1]), inv2(sub2(Q[0], T[0])))
    x3 = sub2(sub2(mul2(l, l), T[0]), Q[0])
    return (x3, sub2(mul2(l, sub2(T[0], x3)), T[1])), line(l, T, xp, yp)
def miller(Q, xp, yp):
    f = ONE12; T = Q
    for bit in bin(XA)[3:]:
        T, l = step_dbl(T, xp, yp)
        f = mul12(sq12(f), l)
        if bit == '1':
            T, l = step_add(T, Q, xp, yp)
            f = mul12(f, l)
    return f

# ---- final exponentiation
def exp_x(f):  # f^x for negative x, f in the cyclotomic subgroup
    return conj12(pow12(f, XA))
def easy(f):
    f = mul12(conj12(f), inv12(f))
    return mul12(frob12(frob12(f)), f)
def hard(f):
    """f^(3 (p^4 - p^2 + 1)/r) = f^(l0 + l1 p + l2 p^2 + l3 p^3) with
    l3 = (x - 1)^2, l2 = l3 x, l1 = l2 x - l3, l0 = l1 x + 3."""
    fx = exp_x(f)
    t3 = mul12(mul12(exp_x(fx), sq12(conj12(fx))), f)   # f^((x-1)^2)
    t2 = exp_x(t3)
    t1 = mul12(exp_x(t2), conj12(t3))
    t0 = mul12(exp_x(t1), mul12(sq12(f), f))
    return mul12(mul12(t0, frob12(t1)), mul12(frob12(frob12(t2)), frob12(frob12(frob12(t3)))))
def final_exp(f): return hard(easy(f))

def pairing_check(pairs):
    f = ONE12
    for (p, q) in pairs:
        if p is None or q is None: continue
        f = mul12(f, miller(q, p[0], p[1]))
    return final_exp(f) == ONE12

# ---- compressed points (ZCash format) and KZG (EIP-4844)
def sqrt_fp(v):
    r = pow(v % P, (P + 1) // 4, P)
    return r if r * r % P == v % P else None
def sqrt_fp2(v):
    a0, a1 = v
    if a1 == 0:
        r = sqrt_fp(a0)
        if r is not None: return (r, 0)
        r = sqrt_fp((-a0) % P)
        return (0, r) if r is not None else None
    n = sqrt_fp((a0 * a0 + a1 * a1) % P)
    if n is None: return None
    for s in (n, P - n):
        x0 = sqrt_fp((a0 + s) * pow(2, P - 2, P) % P)
        if x0 is None or x0 == 0: continue
        x1 = a1 * pow(2 * x0, P - 2, P) % P
        if mul2((x0, x1), (x0, x1)) == (a0 % P, a1 % P): return (x0, x1)
    return None
HALF = (P - 1) // 2
class Invalid(Exception): pass
def flags(b):
    c, inf, s = b[0] >> 7 & 1, b[0] >> 6 & 1, b[0] >> 5 & 1
    if not c or (s and inf): raise Invalid()
    return inf, s
def decompress_g1(b):
    inf, s = flags(b)
    x = int.from_bytes(bytes([b[0] & 0x1f]) + b[1:48], 'big')
    if inf:
        if x != 0: raise Invalid()
        return None
    if x >= P: raise Invalid()
    y = sqrt_fp(x ** 3 + 4)
    if y is None: raise Invalid()
    if (y > HALF) != bool(s): y = P - y
    if g1_mul((x, y), R) is not None: raise Invalid()
    return (x, y)
def decompress_g2(b):
    inf, s = flags(b)
    x1 = int.from_bytes(bytes([b[0] & 0x1f]) + b[1:48], 'big'); x0 = int.from_bytes(b[48:96], 'big')
    if inf: return None
    x = (x0, x1)
    y = sqrt_fp2(add2(mul2(mul2(x, x), x), B2))
    big = y[1] > HALF if y[1] != 0 else y[0] > HALF
    if big != bool(s): y = neg2(y)
    return (x, y)
TAU_G2 = decompress_g2(bytes.fromhex("b5bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d2914e5870cb452d2afaaab24f3499f72185cbfee53492714734429b7b38608e23926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2"))
def neg_g1(p): return None if p is None else (p[0], (-p[1]) % P)
def neg_g2(q): return None if q is None else (q[0], neg2(q[1]))
def kzg_verify(commitment, z, y, proof):
    """EIP-4844 verify_kzg_proof: e(C - [y]G1, -G2) e(proof, [tau - z]G2) == 1."""
    try:
        C = decompress_g1(commitment); W = decompress_g1(proof)
    except Invalid:
        return False
    z = int.from_bytes(z, 'big'); y = int.from_bytes(y, 'big')
    if z >= R or y >= R: return False
    G1, G2 = g1(B.G1), g2(B.G2)
    pmy = g1_add(C, neg_g1(g1_mul(G1, y)))
    xmz = g2_add(TAU_G2, neg_g2(g2_mul(G2, z)))
    return pairing_check([(pmy, neg_g2(G2)), (W, xmz)])

# ---- map to curve (EIP-2537 MAP_FP_TO_G1 0x10, MAP_FP2_TO_G2 0x11):
# simplified SWU onto an isogenous curve, the isogeny, cofactor clearing
# (RFC 9380). Straight-line affine form; compared with py_ecc below.
import py_ecc.optimized_bls12_381.optimized_swu as SWU
def _i(v): return int(v) if not hasattr(v, 'coeffs') else (int(v.coeffs[0]), int(v.coeffs[1]))
ISO1 = dict(A=_i(SWU.ISO_11_A), B=_i(SWU.ISO_11_B), Z=11, K=[[_i(k) for k in ks] for ks in SWU.ISO_11_MAP_COEFFICIENTS])
ISO2 = dict(A=_i(SWU.ISO_3_A), B=_i(SWU.ISO_3_B), Z=_i(SWU.ISO_3_Z), K=[[_i(k) for k in ks] for ks in SWU.ISO_3_MAP_COEFFICIENTS])
H_EFF_G1 = 0xd201000000010001
class Fp:  # Fp operations with the Fp2 interface, so SWU is written once
    zero, one = 0, 1
    add = staticmethod(lambda a, b: (a + b) % P); sub = staticmethod(lambda a, b: (a - b) % P)
    mul = staticmethod(lambda a, b: a * b % P); inv = staticmethod(lambda a: pow(a, P - 2, P))
    neg = staticmethod(lambda a: (-a) % P); sqrt = staticmethod(lambda a: sqrt_fp(a))
    sgn0 = staticmethod(lambda a: a % 2)
class Fp2:
    zero, one = (0, 0), (1, 0)
    add = staticmethod(add2); sub = staticmethod(sub2); mul = staticmethod(mul2)
    inv = staticmethod(lambda a: inv2(a)); neg = staticmethod(neg2); sqrt = staticmethod(lambda a: sqrt_fp2(a))
    sgn0 = staticmethod(lambda a: (a[0] % 2) | ((a[0] == 0) & (a[1] % 2)))
def sswu(F, iso, u):
    A, Bc, Z = iso['A'], iso['B'], iso['Z']
    def poly(x): return F.add(F.mul(F.add(F.mul(x, x), A), x), Bc)
    zu2 = F.mul(Z, F.mul(u, u))
    d = F.add(F.mul(zu2, zu2), zu2)
    if d == F.zero:
        x1 = F.mul(Bc, F.inv(F.mul(Z, A)))
    else:
        x1 = F.mul(F.neg(F.mul(Bc, F.inv(A))), F.add(F.one, F.inv(d)))
    x2 = F.mul(zu2, x1)
    y = F.sqrt(poly(x1))
    x = x1
    if y is None:
        x, y = x2, F.sqrt(poly(x2))
    if F.sgn0(u) != F.sgn0(y):
        y = F.neg(y)
    return x, y
def iso_map(F, iso, pt):
    x, y = pt
    def ev(ks):
        acc = ks[-1]
        for k in reversed(ks[:-1]):
            acc = F.add(F.mul(acc, x), k)
        return acc
    xn, xd, yn, yd = (ev(ks) for ks in iso['K'])
    if xd == F.zero or yd == F.zero: return None
    return (F.mul(xn, F.inv(xd)), F.mul(y, F.mul(yn, F.inv(yd))))
# psi on the twist: (conj(x) c1, conj(y) c2), c1 = 1/(1+u)^((p-1)/3), c2 = 1/(1+u)^((p-1)/2)
PSI_X = inv2(pow2((1, 1), (P - 1) // 3))
PSI_Y = inv2(pow2((1, 1), (P - 1) // 2))
def psi(q): return None if q is None else (mul2(conj2(q[0]), PSI_X), mul2(conj2(q[1]), PSI_Y))
def clear_g2(q):
    """Budroni-Pintore (RFC 9380 G.3): h_eff q with two multiplications by x."""
    def mulx(t): return neg_g2(g2_mul(t, XA))
    t1 = mulx(q)
    t2 = psi(q)
    t3 = psi(psi(g2_add(q, q)))
    t3 = g2_add(t3, neg_g2(t2))
    t2 = mulx(g2_add(t1, t2))
    t3 = g2_add(t3, t2)
    t3 = g2_add(t3, neg_g2(t1))
    return g2_add(t3, neg_g2(q))
def map_g1(u):
    p = iso_map(Fp, ISO1, sswu(Fp, ISO1, u))
    return g1_mul(p, H_EFF_G1)
def map_g2(u):
    return clear_g2(iso_map(Fp2, ISO2, sswu(Fp2, ISO2, u)))

# ---- py_ecc conversions
def g1(p): return None if p is None or B.is_inf(p) else (int(p[0]), int(p[1]))
def g2(q):
    if q is None or B.is_inf(q): return None
    c = lambda v: (int(v.coeffs[0]), int(v.coeffs[1]))
    return (c(q[0]), c(q[1]))

if __name__ == '__main__':
    x = X
    l3 = (x - 1) ** 2; l2 = l3 * x; l1 = l2 * x - l3; l0 = l1 * x + 3
    assert l0 + l1 * P + l2 * P ** 2 + l3 * P ** 3 == 3 * (P ** 4 - P ** 2 + 1) // R
    assert (P ** 4 - P ** 2 + 1) % R == 0
    G1, G2 = g1(B.G1), g2(B.G2)
    assert on_g1(G1) and on_g2(G2)
    assert g1_mul(G1, R) is None and g2_mul(G2, R) is None
    # frob is the p-th power, hard part is a fixed power of the exact one
    f = [(random.randrange(P), random.randrange(P)) for _ in range(6)]
    assert frob12(f) == pow12(f, P)
    e = easy(f)
    assert hard(e) == pow12(e, 3 * (P ** 4 - P ** 2 + 1) // R)
    # group ops against py_ecc
    a, b = random.randrange(1, R), random.randrange(1, R)
    assert g1_mul(G1, a) == g1(B.multiply(B.G1, a))
    assert g2_mul(G2, b) == g2(B.multiply(B.G2, b))
    assert g1_add(g1_mul(G1, a), g1_mul(G1, b)) == g1(B.multiply(B.G1, (a + b) % R))
    # bilinearity and the check
    A = g1(B.multiply(B.G1, a)); Bq = g2(B.multiply(B.G2, b)); C = g1(B.neg(B.multiply(B.G1, a * b % R)))
    assert pairing_check([(A, Bq), (C, G2)])
    assert not pairing_check([(A, Bq), (g1(B.multiply(B.G1, 5)), G2)])
    assert not pairing_check([(G1, G2)])
    assert on_g2(TAU_G2) and g2_mul(TAU_G2, R) is None
    h = bytes.fromhex
    assert kzg_verify(h("8f59a8d2a1a625a17f3fea0fe5eb8c896db3764f3185481bc22f91b4aaffcca25f26936857bc3a7c2539ea8ec3a952b7"),
                      h("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000"),
                      h("1522a4a7f34e1ea350ae07c29c96c7e79655aa926122e95fe69fcbd932ca49e9"),
                      h("a62ad71d14c5719385c0686f1871430475bf3a00f0aa3f7b8dd99a9abc2160744faf0070725e00b60ad9a026a15b1a8c"))
    assert not kzg_verify(h("8f59a8d2a1a625a17f3fea0fe5eb8c896db3764f3185481bc22f91b4aaffcca25f26936857bc3a7c2539ea8ec3a952b7"),
                      h("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000"),
                      h("1522a4a7f34e1ea350ae07c29c96c7e79655aa926122e95fe69fcbd932ca49ea"),
                      h("a62ad71d14c5719385c0686f1871430475bf3a00f0aa3f7b8dd99a9abc2160744faf0070725e00b60ad9a026a15b1a8c"))
    # map to curve against py_ecc (map_to_curve then clear_cofactor)
    import py_ecc.bls.hash_to_curve as HC
    from py_ecc.fields import optimized_bls12_381_FQ as FQo, optimized_bls12_381_FQ2 as FQ2o
    import py_ecc.optimized_bls12_381 as O
    def aff(pt):
        return None if O.is_inf(pt) else O.normalize(pt)
    for u in [0, 1, P - 1] + [random.randrange(P) for _ in range(4)]:
        want = aff(HC.clear_cofactor_G1(HC.map_to_curve_G1(FQo(u))))
        assert map_g1(u) == (None if want is None else (int(want[0]), int(want[1]))), u
    for u in [(0, 0), (1, 0), (0, 1)] + [(random.randrange(P), random.randrange(P)) for _ in range(3)]:
        want = aff(HC.clear_cofactor_G2(HC.map_to_curve_G2(FQ2o(u))))
        c = lambda v: (int(v.coeffs[0]), int(v.coeffs[1]))
        assert map_g2(u) == (None if want is None else (c(want[0]), c(want[1]))), u
    print("bls12-381 reference ok (incl. KZG vector from c-kzg)")
