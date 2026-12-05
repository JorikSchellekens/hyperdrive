"""Write examples/Bls.scenario: EIP-2537 vectors from the reference.

    uv run --with py_ecc scripts/bls/vectors.py examples/Bls.scenario
"""
import sys

import py_ecc.bls12_381 as B
from ref import (B2, P, R, add2, g1, g1_add, g1_mul, g2, g2_add, g2_mul, mul2, on_g1, on_g2)


def fp(v): return '00' * 16 + '%096x' % v
def e1(p): return fp(0) * 2 if p is None else fp(p[0]) + fp(p[1])
def e2(q): return fp(0) * 4 if q is None else fp(q[0][0]) + fp(q[0][1]) + fp(q[1][0]) + fp(q[1][1])
def sc(s): return '%064x' % s


def sqrt_fp(v):
    r = pow(v, (P + 1) // 4, P)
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


def off_subgroup_g1():
    x = 1
    while True:
        y = sqrt_fp((x ** 3 + 4) % P)
        if y is not None and g1_mul((x, y), R) is not None: return (x, y)
        x += 1


def off_subgroup_g2():
    x0 = 1
    while True:
        x = (x0, 1)
        y = sqrt_fp2(add2(mul2(mul2(x, x), x), B2))
        if y is not None and on_g2((x, y)) and g2_mul((x, y), R) is not None: return (x, y)
        x0 += 1


G1, G2 = g1(B.G1), g2(B.G2)
a, b = 1234567, 7654321
A, A2 = g1_mul(G1, a), g1_mul(G1, 2 * a)
Q, Q2 = g2_mul(G2, b), g2_mul(G2, 2 * b)
negA = (A[0], (-A[1]) % P)
negQ = (Q[0], ((-Q[1][0]) % P, (-Q[1][1]) % P))
bad1 = off_subgroup_g1()
bad2 = off_subgroup_g2()
assert on_g1(bad1) and on_g2(bad2)

L = ["# bls12-381 precompiles (EIP-2537) against the EVM: additions, MSMs and",
     "# pairing checks; infinity, malformed encodings, points off the curve and",
     "# outside the subgroup.",
     "deploy Bls() as bls"]
def call(addr, hexs, note): L.append(f"call({addr}, 0x{hexs})   # {note}")

# G1ADD
call(11, e1(A) + e1(G1), "G1ADD")
call(11, e1(A) + e1(A), "G1ADD doubling")
call(11, e1(A) + e1(negA), "G1ADD p + (-p) = infinity")
call(11, e1(None) + e1(A), "G1ADD infinity + p")
call(11, e1(bad1) + e1(G1), "G1ADD point outside the subgroup: allowed")
call(11, e1(A) + e1(G1)[:-2], "G1ADD short input: fails")
call(11, e1((A[0], (A[1] + 1) % P)) + e1(G1), "G1ADD off the curve: fails")
call(11, '01' + e1(A)[2:] + e1(G1), "G1ADD nonzero top bytes: fails")
call(11, '00' * 16 + '%096x' % P + fp(0) + e1(G1), "G1ADD x = p: fails")
# G2ADD
call(13, e2(Q) + e2(G2), "G2ADD")
call(13, e2(Q) + e2(Q), "G2ADD doubling")
call(13, e2(Q) + e2(negQ), "G2ADD q + (-q) = infinity")
call(13, e2(bad2) + e2(G2), "G2ADD point outside the subgroup: allowed")
call(13, e2(Q)[:-64] + fp((Q[1][1] + 1) % P) + e2(G2), "G2ADD off the curve: fails")
# G1MSM
call(12, e1(G1) + sc(a), "G1MSM one pair")
call(12, e1(G1) + sc(a) + e1(A) + sc(3), "G1MSM two pairs")
call(12, e1(G1) + sc(0), "G1MSM scalar 0")
call(12, e1(G1) + sc(R), "G1MSM scalar r")
call(12, e1(G1) + sc(2 ** 256 - 1), "G1MSM scalar 2^256 - 1")
call(12, e1(None) + sc(5), "G1MSM infinity")
call(12, e1(bad1) + sc(1), "G1MSM point outside the subgroup: fails")
call(12, "", "G1MSM empty: fails")
# G2MSM
call(14, e2(G2) + sc(b), "G2MSM one pair")
call(14, e2(G2) + sc(b) + e2(Q) + sc(7), "G2MSM two pairs")
call(14, e2(bad2) + sc(1), "G2MSM point outside the subgroup: fails")
# PAIRING
C = g1_mul(G1, (R - a * b % R) % R)
call(15, e1(A) + e2(Q) + e1(C) + e2(G2), "PAIRING e(aG1, bG2) e(-abG1, G2) = 1")
call(15, e1(A) + e2(Q) + e1(g1_mul(G1, 5)) + e2(G2), "PAIRING false")
call(15, e1(G1) + e2(G2), "PAIRING e(G1, G2) alone: false")
call(15, e1(None) + e2(G2), "PAIRING infinity: true")
call(15, e1(bad1) + e2(G2), "PAIRING G1 outside the subgroup: fails")
call(15, e1(G1) + e2(bad2), "PAIRING G2 outside the subgroup: fails")
call(15, "", "PAIRING empty: fails")
# KZG point evaluation (0x0a)
import hashlib
from ref import HALF
def compress(p, flags_override=None):
    if p is None: return bytes([0xc0]) + bytes(47)
    x, y = p
    b = bytearray(x.to_bytes(48, 'big'))
    b[0] |= 0x80 | (0x20 if y > HALF else 0)
    return bytes(b)
def vh(c): return bytes([1]) + hashlib.sha256(c).digest()[1:]
def kzg(c, z, y, w, note, hash_of=None):
    L.append(f"call(10, 0x{(vh(hash_of if hash_of is not None else c) + z + y + c + w).hex()})   # KZG {note}")
h = bytes.fromhex
C = h("8f59a8d2a1a625a17f3fea0fe5eb8c896db3764f3185481bc22f91b4aaffcca25f26936857bc3a7c2539ea8ec3a952b7")
Z = h("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000")
Y = h("1522a4a7f34e1ea350ae07c29c96c7e79655aa926122e95fe69fcbd932ca49e9")
W = h("a62ad71d14c5719385c0686f1871430475bf3a00f0aa3f7b8dd99a9abc2160744faf0070725e00b60ad9a026a15b1a8c")
INF = compress(None)
def b32(v): return v.to_bytes(32, 'big')
kzg(C, Z, Y, W, "c-kzg verify_kzg_proof_case_correct_proof_4_4")
kzg(C, Z, b32(int.from_bytes(Y, 'big') + 1), W, "wrong y: fails")
kzg(C, Z, Y, W, "versioned hash of another commitment: fails", hash_of=W)
kzg(compress(g1_mul(G1, 5)), b32(3), b32(5), INF, "constant polynomial 5: proof at infinity")
kzg(compress(g1_mul(G1, 5)), b32(3), b32(6), INF, "constant polynomial, wrong value: fails")
kzg(INF, b32(0), b32(0), INF, "zero polynomial")
kzg(C, b32(R), Y, W, "z = r: fails")
kzg(bytes([0xc0]) + bytes(46) + b"\x01", Z, Y, W, "infinity flag with nonzero x: fails")
kzg(bytes([C[0] & 0x7f]) + C[1:], Z, Y, W, "compression flag clear: fails")
kzg(compress(bad1), b32(1), b32(1), INF, "commitment outside the subgroup: fails")
L.append(f"call(10, 0x{(vh(C) + Z + Y + C + W).hex()[:-2]})   # KZG short input: fails")
# MAP_FP_TO_G1 (0x10), MAP_FP2_TO_G2 (0x11)
call(16, fp(0), "MAP_FP_TO_G1 u = 0")
call(16, fp(1), "MAP_FP_TO_G1 u = 1")
call(16, fp(P - 1), "MAP_FP_TO_G1 u = p - 1")
call(16, fp(0x1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef12345678), "MAP_FP_TO_G1")
call(16, '00' * 16 + '%096x' % P, "MAP_FP_TO_G1 u = p: fails")
call(16, fp(1)[:-2], "MAP_FP_TO_G1 short input: fails")
call(17, fp(0) + fp(0), "MAP_FP2_TO_G2 u = 0")
call(17, fp(1) + fp(0), "MAP_FP2_TO_G2 u = 1")
call(17, fp(0) + fp(1), "MAP_FP2_TO_G2 u = i")
call(17, fp(0xabcdef0123456789abcdef0123456789abcdef0123456789) + fp(P - 7), "MAP_FP2_TO_G2")
call(17, fp(1) + '00' * 16 + '%096x' % P, "MAP_FP2_TO_G2 c1 = p: fails")
open(sys.argv[1], 'w').write("\n".join(L) + "\n")
print(len(L), "lines")
