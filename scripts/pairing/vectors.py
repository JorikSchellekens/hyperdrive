import random, sys
from ref import *
random.seed(7)
g1, g2 = B.G1, B.G2
def w(x): return '%064x' % x
def g1enc(p): return w(int(p[0])) + w(int(p[1])) if p is not None else w(0)*2
def g2enc(q):
    if q is None: return w(0)*4
    x, y = q
    return w(int(x.coeffs[1])) + w(int(x.coeffs[0])) + w(int(y.coeffs[1])) + w(int(y.coeffs[0]))
def tup2(p): return '[%d, %d]' % (int(p[0]), int(p[1]))
def tup4(q): return '[%d, %d, %d, %d]' % (int(q[0].coeffs[1]), int(q[0].coeffs[0]), int(q[1].coeffs[1]), int(q[1].coeffs[0]))
a, b = 1234567, 7654321
A = B.multiply(g1, a); Bq = B.multiply(g2, b); C = B.neg(B.multiply(g1, a * b % R))
lines = ["# bn254 pairing check (0x08) against the EVM: Groth16-shaped checks,",
         "# infinity, malformed input, points off the curve and outside G2's subgroup.",
         "deploy Pairing() as p"]
lines.append("pair2(%s, %s, %s, %s)   # e(aG1, bG2) e(-abG1, G2) = 1" % (tup2(A), tup4(Bq), tup2(C), tup4(g2)))
lines.append("pair2(%s, %s, %s, %s)   # off by one: false" % (tup2(A), tup4(Bq), tup2(B.neg(B.multiply(g1, a*b % R + 1))), tup4(g2)))
lines.append("check(0x)   # empty: true")
lines.append("check(0x%s)   # e(G1, G2) alone: false" % (g1enc(g1) + g2enc(g2)))
lines.append("check(0x%s)   # infinity in G1: true" % (g1enc(None) + g2enc(g2)))
lines.append("check(0x%s)   # infinity in G2: true" % (g1enc(g1) + g2enc(None)))
lines.append("check(0x%s)   # three pairs" % (g1enc(A) + g2enc(Bq) + g1enc(C) + g2enc(g2) + g1enc(g1) + g2enc(None)))
lines.append("check(0x%s)   # length not a multiple of 192: fails" % (g1enc(g1) + g2enc(g2))[:-2])
lines.append("check(0x%s)   # x >= P: fails" % (w(P) + w(2) + g2enc(g2)))
lines.append("check(0x%s)   # G1 point off the curve: fails" % (w(1) + w(3) + g2enc(g2)))
bad = g2enc(g2); bad = bad[:-64] + w((int(g2[1].coeffs[0]) + 1) % P)
lines.append("check(0x%s)   # G2 point off the twist: fails" % (g1enc(g1) + bad))
# a twist point outside the order-r subgroup
from ref import on_twist, f2, mul2, add2, B2 as B2r
def sqrt_fp2(v):
    # p = 3 mod 4: use the complex method
    a0, a1 = v
    import math
    def sqrtp(x):
        r = pow(x, (P + 1) // 4, P)
        return r if r * r % P == x % P else None
    if a1 == 0:
        r = sqrtp(a0)
        return (r, 0) if r is not None else None
    n = sqrtp((a0 * a0 + a1 * a1) % P)
    if n is None: return None
    for s in (n, P - n):
        t = (a0 + s) * pow(2, P - 2, P) % P
        x0 = sqrtp(t)
        if x0 is None: continue
        x1 = a1 * pow(2 * x0, P - 2, P) % P
        if (x0 * x0 - x1 * x1) % P == a0 % P: return (x0, x1)
    return None
xx = 1
while True:
    x = (xx, 1)
    y = sqrt_fp2(add2(mul2(mul2(x, x), x), B2r))
    if y is not None and mul2(y, y) == add2(mul2(mul2(x, x), x), B2r): break
    xx += 1
assert on_twist((x, y)) and mul2pt((x, y), R) is not None
lines.append("check(0x%s)   # G2 point on the twist, outside the subgroup: fails" % (g1enc(g1) + w(x[1]) + w(x[0]) + w(y[1]) + w(y[0])))
open(sys.argv[1], 'w').write("\n".join(lines) + "\n")
print(len(lines), "lines")
