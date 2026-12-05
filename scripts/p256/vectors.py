"""Write examples/P256.scenario: P256VERIFY vectors (valid signatures from
python-ecdsa, then each way a check can fail).

    uv run --with ecdsa scripts/p256/vectors.py examples/P256.scenario
"""
import hashlib
import sys

from ecdsa import NIST256p, SigningKey
from ecdsa.util import sigencode_strings

N = NIST256p.order
P = NIST256p.curve.p()
sk = SigningKey.from_secret_exponent(0x1234567890abcdef, curve=NIST256p)
vk = sk.get_verifying_key()
X, Y = vk.pubkey.point.x(), vk.pubkey.point.y()
H = hashlib.sha256(b"hyperdrive").digest()
r, s = (int.from_bytes(v, "big") for v in sk.sign_digest_deterministic(H, sigencode=sigencode_strings, hashfunc=hashlib.sha256))
h = int.from_bytes(H, "big")


def w(v): return "0x%064x" % v


L = ["# P256VERIFY (0x100) against the EVM: valid signatures, and every way the",
     "# check fails (it returns empty output, the call itself succeeds).",
     "deploy P256() as p"]
def verify(h, r, s, x, y, note): L.append(f"verify({w(h)}, {w(r)}, {w(s)}, {w(x)}, {w(y)})   # {note}")
verify(h, r, s, X, Y, "valid")
verify(h, r, N - s, X, Y, "valid with high s (no malleability check)")
verify(h ^ 1, r, s, X, Y, "other message: false")
verify(h, r, s, X, (Y + 1) % P, "public key off the curve: false")
verify(h, r, s, 0, 0, "public key at infinity: false")
verify(h, 0, s, X, Y, "r = 0: false")
verify(h, r, N, X, Y, "s = n: false")
verify(h, r + N if r + N < 2 ** 256 else r, s, X, Y, "r + n: false")
verify(h, r, s, X + P if X + P < 2 ** 256 else X, Y, "x + p: false")
sk2 = SigningKey.from_secret_exponent(7, curve=NIST256p)
H2 = (N + 5).to_bytes(32, "big")  # a hash above n: reduced mod n
r2, s2 = (int.from_bytes(v, "big") for v in sk2.sign_digest_deterministic(H2, sigencode=sigencode_strings, hashfunc=hashlib.sha256, allow_truncate=True))
p2 = sk2.get_verifying_key().pubkey.point
verify(N + 5, r2, s2, p2.x(), p2.y(), "hash above n")
L.append(f"raw(0x{'%064x' % h}{'%064x' % r}{'%064x' % s}{'%064x' % X})   # short input: empty output")
L.append(f"raw(0x{'%064x' % h}{'%064x' % r}{'%064x' % s}{'%064x' % X}{'%064x' % Y}00)   # long input: empty output")
open(sys.argv[1], "w").write("\n".join(L) + "\n")
print(len(L), "lines")
