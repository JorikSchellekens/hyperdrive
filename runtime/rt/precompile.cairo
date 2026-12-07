//! EVM precompiles (HD0168): 0x01 ecrecover, 0x02 sha256, 0x03 ripemd160,
//! 0x04 identity, 0x05 modexp (moduli up to 32 bytes), 0x06 ecAdd and 0x07
//! ecMul on bn254 (rt::bn254), 0x08 the bn254 pairing check (rt::pairing),
//! 0x09 blake2f, 0x0a KZG point evaluation and 0x0b..0x11 bls12-381
//! (rt::bls), 0x100 P256VERIFY (secp256r1 syscalls).

use starknet::secp256k1::Secp256k1Point;
use starknet::secp256r1::Secp256r1Point;
use starknet::secp256_trait::{Secp256PointTrait, Secp256Trait};
use starknet::SyscallResultTrait;
use core::math::{u256_inv_mod, u256_mul_mod_n};
use core::circuit::{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_mul, u384,
};
use super::bytes::{self, Bytes};

/// Output of precompile `addr` on `input`, or None if the precompile fails
/// (invalid bn254 points), which makes the call return 0 as on the EVM.
/// The precompile addresses of the Osaka EVM: 0x01..0x11 and 0x100.
pub fn is_precompile(addr: u256) -> bool {
    (addr != 0 && addr <= 0x11) || addr == 0x100
}

/// Registry names of the precompile classes (runtime/precompiles.cairo).
/// One class with every precompile is over Starknet's class size limit
/// (81,920 CASM felts), so they are split by address: HdPrecompiles
/// (0x01..0x09, 0x100) and HdPrecompilesBls (0x0a..0x11).
pub const CLASS: felt252 = 'hd.precompiles';
pub const CLASS_BLS: felt252 = 'hd.precompiles.bls';

/// Registry name of the class that runs precompile `addr`.
pub fn class_of(addr: u256) -> felt252 {
    if addr >= 0x0a && addr <= 0x11 {
        CLASS_BLS
    } else {
        CLASS
    }
}

/// Added to the address a contract passes to a precompile class when it
/// was built with hyperdrive.toml `[precompiles] proved_g2 = true`: the
/// bls12-381 and bn254 subgroup checks test [r]q = O and MAP_FP2_TO_G2
/// clears the cofactor by [h_eff] (the proved mode, rt::bls, rt::pairing).
/// The classes are shared, so the mode travels with each call.
pub const PROVED: u256 = 0x100000000000000000000000000000000;

/// The precompile address and the mode of an address word (`call`).
fn split(word: u256) -> (u256, bool) {
    if word.high == 1 {
        (word.low.into(), true)
    } else {
        (word, false)
    }
}

/// Precompile `addr` on `input`, run in its shared class (class_of) by
/// library call: `run` below, with the same result.
pub fn call(addr: u256, input: @Bytes) -> Option<Bytes> {
    let registry: starknet::ContractAddress = super::alias::registry().try_into().unwrap();
    let class = *starknet::syscalls::call_contract_syscall(registry, selector!("class_of"), array![class_of(addr)].span())
        .unwrap_syscall()[0];
    assert(class != 0, 'hd: precompiles not declared');
    let enc = bytes::to_felts(input);
    let word = if crate::precompile_mode::PROVED_G2 {
        addr + PROVED
    } else {
        addr
    };
    let mut args = array![word.low.into(), word.high.into(), enc.len().into()];
    args.append_span(enc.span());
    let r = starknet::syscalls::library_call_syscall(class.try_into().unwrap(), selector!("run"), args.span())
        .unwrap_syscall();
    // r is the serialized Span: [n, ok, len, chunks...].
    if *r[1] == 0 {
        return None;
    }
    Some(bytes::from_felts(r.slice(2, r.len() - 2)))
}

/// Output of precompile `addr` on `input`, or None if the precompile fails.
/// Each class runs its group (run_misc, run_bls); this is their union.
/// `addr` may carry the mode (PROVED).
pub fn run(addr: u256, input: @Bytes) -> Option<Bytes> {
    let (a, _) = split(addr);
    if class_of(a) == CLASS_BLS {
        run_bls(addr, input)
    } else {
        run_misc(addr, input)
    }
}

/// The precompiles of HdPrecompilesBls: 0x0a..0x11 (plus PROVED for the
/// proved mode).
pub fn run_bls(addr: u256, input: @Bytes) -> Option<Bytes> {
    let (addr, proved) = split(addr);
    if addr == 0x0a {
        return super::bls::kzg(input, proved);
    }
    if addr == 0x0b {
        return super::bls::g1add(input);
    }
    if addr == 0x0c {
        return super::bls::g1msm(input, proved);
    }
    if addr == 0x0d {
        return super::bls::g2add(input);
    }
    if addr == 0x0e {
        return super::bls::g2msm(input, proved);
    }
    if addr == 0x0f {
        return super::bls::pairing(input, proved);
    }
    if addr == 0x10 {
        return super::bls::map_fp_to_g1(input);
    }
    if addr == 0x11 {
        return super::bls::map_fp2_to_g2(input, proved);
    }
    core::panics::panic(array!['hd: precompile class mismatch', addr.low.into()])
}

/// The precompiles of HdPrecompiles: 0x01..0x09 and 0x100 (plus PROVED for
/// the proved mode).
pub fn run_misc(addr: u256, input: @Bytes) -> Option<Bytes> {
    let (addr, proved) = split(addr);
    if addr == 0x100 {
        return Some(p256verify(input));
    }
    if addr == 6 {
        return super::bn254::ec_add(input);
    }
    if addr == 7 {
        return super::bn254::ec_mul(input);
    }
    if addr == 8 {
        return super::pairing::pairing(input, proved);
    }
    if addr == 9 {
        return super::blake2f::blake2f(input);
    }
    Some(run_total(addr, input))
}

/// The precompiles that always succeed (invalid ecrecover input gives empty
/// output, as on the EVM).
fn run_total(addr: u256, input: @Bytes) -> Bytes {
    if addr == 1 {
        return ecrecover(input);
    }
    if addr == 2 {
        return sha256(input);
    }
    if addr == 3 {
        return super::ripemd::ripemd160(input);
    }
    if addr == 4 {
        return input.clone();
    }
    if addr == 5 {
        return modexp(input);
    }
    core::panics::panic(array!['hd: precompile unsupported', addr.low.into()])
}

/// Input word k (zero-padded past the end, as precompiles read input).
fn word(input: @Bytes, k: u32) -> u256 {
    bytes::load(input, (32 * k).into())
}

fn one_word(w: u256) -> Bytes {
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, w.high);
    bytes::push_chunk(ref b, w.low);
    bytes::finish(b)
}

const K1_N: u256 = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;

/// The address of public key (x, y): the low 20 bytes of keccak(x || y).
fn eth_address(x: u256, y: u256) -> Bytes {
    let h = core::keccak::keccak_u256s_be_inputs(array![x, y].span());
    let h = u256 { low: core::integer::u128_byte_reverse(h.high), high: core::integer::u128_byte_reverse(h.low) };
    one_word(u256 { low: h.low, high: h.high % 0x100000000 })
}

/// ecrecover(hash, v, r, s) -> the signer's address as a word, or empty
/// output if v is not 27 or 28, r or s is not in [1, n), r is not the x
/// coordinate of a curve point, or the recovered key is infinity. As on the
/// EVM, s above n/2 is accepted. The key is u1 G + u2 R with
/// u1 = -hash/r, u2 = s/r (mod n) and R = (r, y) of parity v - 27: on the
/// builtins (ecdsa::k1_mul2), or by syscalls when a step is exceptional.
fn ecrecover(input: @Bytes) -> Bytes {
    let hash = word(input, 0);
    let v = word(input, 1);
    let r = word(input, 2);
    let s = word(input, 3);
    if v != 27 && v != 28 {
        return bytes::empty();
    }
    if r == 0 || r >= K1_N || s == 0 || s >= K1_N {
        return bytes::empty();
    }
    let rp = match Secp256Trait::<Secp256k1Point>::secp256_ec_get_point_from_x_syscall(r, v == 28).unwrap_syscall() {
        Some(p) => p,
        None => { return bytes::empty(); },
    };
    let (rx, ry) = rp.get_coordinates().unwrap_syscall();
    let n: NonZero<u256> = K1_N.try_into().unwrap();
    let r_inv: u256 = u256_inv_mod(r, n).unwrap().into();
    let u1 = u256_mul_mod_n(hash, r_inv, n);
    let u1 = if u1 == 0 { 0 } else { K1_N - u1 };
    let u2 = u256_mul_mod_n(s, r_inv, n);
    let (x, y) = match ecdsa::k1_mul2(u1, u2, ecdsa::Pt { x: rx.into(), y: ry.into() }) {
        Some(q) => (q.x.try_into().unwrap(), q.y.try_into().unwrap()),
        None => {
            let g = Secp256Trait::<Secp256k1Point>::get_generator_point();
            let q = g.mul(u1).unwrap_syscall().add(rp.mul(u2).unwrap_syscall()).unwrap_syscall();
            q.get_coordinates().unwrap_syscall()
        },
    };
    if x == 0 && y == 0 {
        return bytes::empty();
    }
    eth_address(x, y)
}

const P256_P: u256 = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff;
const P256_N: u256 = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551;

/// P256VERIFY (EIP-7951): input h, r, s, qx, qy (32 bytes each). A 32-byte 1
/// if r, s are in [1, n), Q is a point on secp256r1 (not infinity) and the
/// x coordinate of h/s G + r/s Q is r mod n; empty output otherwise. The
/// call itself always succeeds. The sum runs on the builtins
/// (ecdsa::r1_mul2), or by syscalls when a step is exceptional.
fn p256verify(input: @Bytes) -> Bytes {
    if input.len != 160 {
        return bytes::empty();
    }
    let h = word(input, 0);
    let r = word(input, 1);
    let s = word(input, 2);
    let qx = word(input, 3);
    let qy = word(input, 4);
    if r == 0 || r >= P256_N || s == 0 || s >= P256_N || qx >= P256_P || qy >= P256_P || (qx == 0 && qy == 0) {
        return bytes::empty();
    }
    let q = match Secp256Trait::<Secp256r1Point>::secp256_ec_new_syscall(qx, qy).unwrap_syscall() {
        Some(q) => q,
        None => { return bytes::empty(); },
    };
    let n: NonZero<u256> = P256_N.try_into().unwrap();
    let s_inv: u256 = u256_inv_mod(s, n).unwrap().into();
    let u1 = u256_mul_mod_n(h, s_inv, n);
    let u2 = u256_mul_mod_n(r, s_inv, n);
    let (x, y) = match ecdsa::r1_mul2(u1, u2, ecdsa::Pt { x: qx.into(), y: qy.into() }) {
        Some(p) => (p.x.try_into().unwrap(), p.y.try_into().unwrap()),
        None => {
            let g = Secp256Trait::<Secp256r1Point>::get_generator_point();
            let sum = g.mul(u1).unwrap_syscall().add(q.mul(u2).unwrap_syscall()).unwrap_syscall();
            sum.get_coordinates().unwrap_syscall()
        },
    };
    if x == 0 && y == 0 {
        return bytes::empty();
    }
    if x % P256_N == r {
        one_word(1)
    } else {
        bytes::empty()
    }
}

/// sha256(input) as one big-endian word
pub(crate) fn sha256(input: @Bytes) -> Bytes {
    let mut arr: ByteArray = "";
    let mut i = 0;
    let n = input.len;
    while i < n {
        arr.append_byte(bytes::byte_at(input, i));
        i += 1;
    }
    let h = core::sha256::compute_sha256_byte_array(@arr);
    let [a, b, c, d, e, f, g, k] = h;
    let w = |x: u32, y: u32, z: u32, t: u32| -> u128 {
        let x: u128 = x.into();
        let y: u128 = y.into();
        let z: u128 = z.into();
        let t: u128 = t.into();
        ((x * 0x100000000 + y) * 0x100000000 + z) * 0x100000000 + t
    };
    let mut out = bytes::builder();
    bytes::push_chunk(ref out, w(a, b, c, d));
    bytes::push_chunk(ref out, w(e, f, g, k));
    bytes::finish(out)
}

/// A length word of the modexp header, which must fit a u32.
fn length(input: @Bytes, k: u32) -> u32 {
    match word(input, k).try_into() {
        Some(n) => n,
        None => core::panics::panic(array!['hd: modexp length too large']),
    }
}

/// (a + b) mod m for a, b < m.
fn addmod(a: u256, b: u256, m: u256) -> u256 {
    let (s, overflow) = core::num::traits::OverflowingAdd::overflowing_add(a, b);
    if overflow || s >= m {
        core::num::traits::WrappingSub::wrapping_sub(s, m)
    } else {
        s
    }
}

/// The len <= 32 big-endian bytes at `at` (zero past the end) as a word.
fn be_word(input: @Bytes, at: u32, len: u32) -> u256 {
    let w = bytes::load_word(input, at);
    if len == 32 {
        return w;
    }
    if len == 0 {
        return 0;
    }
    w / core::num::traits::Pow::pow(256_u256, 32 - len)
}

/// x * y mod m on the modular-arithmetic builtins, for x, y < m.
fn mulm(x: u384, y: u384, m: CircuitModulus) -> u384 {
    let a = CircuitElement::<CircuitInput<0>> {};
    let b = CircuitElement::<CircuitInput<1>> {};
    let o = circuit_mul(a, b);
    let outputs = (o,).new_inputs().next(x).next(y).done().eval(m).unwrap();
    outputs.get_output(o)
}

/// r^16 * t mod m, for r, t < m: one window of the exponentiation.
fn sq4mulm(r: u384, t: u384, m: CircuitModulus) -> u384 {
    let a = CircuitElement::<CircuitInput<0>> {};
    let b = CircuitElement::<CircuitInput<1>> {};
    let a2 = circuit_mul(a, a);
    let a4 = circuit_mul(a2, a2);
    let a8 = circuit_mul(a4, a4);
    let a16 = circuit_mul(a8, a8);
    let o = circuit_mul(a16, b);
    let outputs = (o,).new_inputs().next(r).next(t).done().eval(m).unwrap();
    outputs.get_output(o)
}

/// modexp (EIP-198): header (len B, len E, len M), then B, E, M big-endian,
/// all read zero-padded. Output: B^E mod M as len(M) bytes (0 when M = 0).
/// Moduli longer than 32 bytes (RSA-sized) fail with an error.
///
/// For M > 1 the arithmetic runs on the modular-arithmetic builtins (any
/// modulus works there: no inverse is taken): base^d for d < 16 tabled,
/// then 4-bit fixed windows over E from its first nonzero nibble.
fn modexp(input: @Bytes) -> Bytes {
    core::internal::revoke_ap_tracking();
    let bl = length(input, 0);
    let el = length(input, 1);
    let ml = length(input, 2);
    if ml == 0 {
        return bytes::empty();
    }
    assert(ml <= 32, 'hd: modexp modulus > 32 bytes');
    let base_at = 96;
    let exp_at = base_at + bl;
    let mod_at = exp_at + el;
    let m = be_word(input, mod_at, ml);
    let mut r: u256 = 0;
    if m > 1 {
        // Base mod m: one word, or by Horner's rule over its bytes.
        let b = if bl <= 32 {
            be_word(input, base_at, bl) % m
        } else {
            let n: NonZero<u256> = m.try_into().unwrap();
            let mut b: u256 = 0;
            let mut i = 0;
            while i < bl {
                let byte: u256 = bytes::byte_at(input, base_at + i).into();
                b = addmod(u256_mul_mod_n(b, 256, n), byte % m, m);
                i += 1;
            }
            b
        };
        let m384: u384 = m.into();
        let modulus = TryInto::<_, CircuitModulus>::try_into([m384.limb0, m384.limb1, m384.limb2, m384.limb3])
            .unwrap();
        let b: u384 = b.into();
        let one: u384 = 1_u256.into();
        let mut table: Array<u384> = array![one, b];
        let mut d = 2;
        while d < 16 {
            table.append(mulm(*table.at(d - 1), b, modulus));
            d += 1;
        }
        let mut acc: Option<u384> = None;
        let mut i = 0;
        while i < el {
            let byte: u32 = bytes::byte_at(input, exp_at + i).into();
            for d in array![byte / 16, byte % 16] {
                acc = match acc {
                    None => if d == 0 { None } else { Some(*table.at(d)) },
                    Some(x) => Some(sq4mulm(x, *table.at(d), modulus)),
                };
            }
            i += 1;
        }
        r = match acc {
            Some(x) => x.try_into().unwrap(),
            None => 1,
        };
    }
    // The last ml bytes of the result word.
    let w = one_word(r);
    let mut out = bytes::builder();
    let mut i = 32 - ml;
    while i < 32 {
        bytes::push(ref out, bytes::byte_at(@w, i));
        i += 1;
    }
    bytes::finish(out)
}

// BEGIN ecdsa: generated by scripts/ecdsa/gen.py; do not edit by hand.
/// u1 G + u2 Q on secp256k1 and secp256r1 for ecrecover (0x01) and
/// P256VERIFY (0x100), on Cairo's AddMod/MulMod builtins: Straus' method
/// with 4-bit windows (64 windows of four doublings and up to two
/// additions, each window one circuit), G's multiples tabled as constants.
/// Affine formulas; every circuit is fallible (an inverse of zero gives
/// None) and an exceptional step sends the caller to the exact syscall
/// path, so results match the EVM exactly. One Secp256k1Mul syscall costs
/// about 76k steps (Secp256r1Mul 125k), which is what this replaces.
pub(crate) mod ecdsa {
use core::circuit::{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_add, circuit_inverse, circuit_mul, circuit_sub, u384,
};

/// An affine point.
#[derive(Copy, Drop, PartialEq)]
pub(crate) struct Pt {
    pub x: u384,
    pub y: u384,
}

/// The base-16 digits of s, most significant first.
fn nibbles(s: u256) -> Span<u8> {
    let mut rev: Array<u8> = array![];
    let mut w = s.low;
    let mut k: u32 = 0;
    while k < 64 {
        if k == 32 {
            w = s.high;
        }
        let (q, r) = DivRem::div_rem(w, 16);
        rev.append(r.try_into().unwrap());
        w = q;
        k += 1;
    }
    let mut out: Array<u8> = array![];
    let mut k: u32 = 64;
    while k > 0 {
        k -= 1;
        out.append(*rev.at(k));
    }
    out.span()
}

fn k1_modulus() -> CircuitModulus {
    TryInto::<_, CircuitModulus>::try_into([0xfffffffffffffffefffffc2f, 0xffffffffffffffffffffffff, 0xffffffffffffffff, 0x0]).unwrap()
}

/// j G for j = 1..15.
fn k1_gtable() -> Span<Pt> {
    array![
        Pt { x: u384 { limb0: 0x2dce28d959f2815b16f81798, limb1: 0x55a06295ce870b07029bfcdb, limb2: 0x79be667ef9dcbbac, limb3: 0x0 }, y: u384 { limb0: 0xa68554199c47d08ffb10d4b8, limb1: 0x5da4fbfc0e1108a8fd17b448, limb2: 0x483ada7726a3c465, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x8cef3ca7abac09b95c709ee5, limb1: 0x3045406e95c07cd85c778e4b, limb2: 0xc6047f9441ed7d6d, limb3: 0x0 }, y: u384 { limb0: 0x3266d0e1236431a950cfe52a, limb1: 0xa3c58419466ceaeef7f63265, limb2: 0x1ae168fea63dc339, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x836f99b08601f113bce036f9, limb1: 0x49344f85f89d5229b531c845, limb2: 0xf9308a019258c310, limb3: 0x0 }, y: u384 { limb0: 0x34c2231b6cb9fd7584b8e672, limb1: 0xfe337e62a37f3566500a999, limb2: 0x388f7b0f632de814, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xee0758474fa94abe8c4cd13, limb1: 0x581e4904930b1404cc6c1390, limb2: 0xe493dbf1c10d80f3, limb3: 0x0 }, y: u384 { limb0: 0xbfbdfe40cfe97bdc47739922, limb1: 0x5642e2098ea51448d967ae33, limb2: 0x51ed993ea0d455b7, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xdc619ab7cba8d569b240efe4, limb1: 0x55b4a7250a5c5128e88b84bd, limb2: 0x2f8bde4d1a072093, limb3: 0x0 }, y: u384 { limb0: 0xab0d6840dca87d3aa6ac62d6, limb1: 0xd4dba9dda6c9c426f788271b, limb2: 0xd8ac222636e5e3d6, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x8568a18b2f057a1460297556, limb1: 0x20453a14355235d382f6472f, limb2: 0xfff97bd5755eeea4, limb3: 0x0 }, y: u384 { limb0: 0x518fe4a03c870c36b075f297, limb1: 0xf3be96017f45c560de80f0f6, limb2: 0xae12777aacfbb620, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x330e39ce92bddedcac4f9bc, limb1: 0xa398f365f2ea7a0e3d419b7e, limb2: 0x5cbdf0646e5db4ea, limb3: 0x0 }, y: u384 { limb0: 0x13fde7b5a5082628087264da, limb1: 0xa3178d6d861a54dba813d0b8, limb2: 0x6aebca40ba255960, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xe5af888a67784ef3e10a2a01, limb1: 0xaff3843fb70f3c2f0a1bdd05, limb2: 0x2f01e5e15cca351d, limb3: 0x0 }, y: u384 { limb0: 0xba5b7617b5da2cb76cbde904, limb1: 0x293d082a132d13b4c2e213d6, limb2: 0x5c4da8a741539949, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x4c57e714c35f110dfc27ccbe, limb1: 0x9ad178a9f559abde0979697, limb2: 0xacd484e2f0c7f653, limb3: 0x0 }, y: u384 { limb0: 0x375f8e0f05cc262ac64f9c37, limb1: 0x64380971763b61e9add888a4, limb2: 0xcc338921b0a7d9fd, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x1943c2b752a68e2a47e247c7, limb1: 0x35477c7b1ae6ae5d3442d49b, limb2: 0xa0434d9e47f3c862, limb3: 0x0 }, y: u384 { limb0: 0xd877a1593cbee53b037368d7, limb1: 0xa3b6c7e693a24c696f794c2e, limb2: 0x893aba425419bc27, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xe5c17891bbec17895da008cb, limb1: 0x5ef4246b70c65aac5649980b, limb2: 0x774ae7f858a9411e, limb3: 0x0 }, y: u384 { limb0: 0xdff9d6a8301d74c9c953c61b, limb1: 0x243dd56d7b7b365372db1e2, limb2: 0xd984a032eb6b5e19, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x9620095bc5b0f47070afe85a, limb1: 0x15c38f004d734633687cf441, limb2: 0xd01115d548e7561b, limb3: 0x0 }, y: u384 { limb0: 0xd9a86d526b051b13f4062327, limb1: 0xa8b64537e17bd81579238c5d, limb2: 0xa9f34ffdc815e0d7, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x610e58cddeeddf8f19405aa8, limb1: 0xc7d1d205c3748651b075fbc6, limb2: 0xf28773c2d975288b, limb3: 0x0 }, y: u384 { limb0: 0x521fa91f29b5cb52db03ed81, limb1: 0x758212eb65cdaf473a1a06da, limb2: 0xab0902e8d880a89, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x678949e6e49b241a60e823e4, limb1: 0xfd64e67f07d38e3226aa7b63, limb2: 0x499fdf9e895e719c, limb3: 0x0 }, y: u384 { limb0: 0x7a3f95bcc65f40d403a13f5b, limb1: 0x90f044e4a7b3d464464279c2, limb2: 0xcac2f6c4b54e8551, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x3c85f79e44adbcf8e27e080e, limb1: 0x5a465ae3095ff41131e5946f, limb2: 0xd7924d4f7d43ea96, limb3: 0x0 }, y: u384 { limb0: 0xd896d3a5c504dc9ff6a26b58, limb1: 0x83842ec228cc6defea40af2b, limb2: 0x581e2872a86c72a6, limb3: 0x0 } },
    ]
        .span()
}

/// u1 G + u2 q on k1 for q on the curve, both scalars below n; None
/// when a step is exceptional (then the caller takes the exact path).
pub(crate) fn k1_mul2(u1: u256, u2: u256, q: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let gt = k1_gtable();
    let mut qt: Array<Pt> = array![q, k1_dbl(q)?];
    let mut j: u32 = 2;
    while j < 15 {
        qt.append(k1_add(*qt.at(j - 1), q)?);
        j += 1;
    }
    let (d1, d2) = (nibbles(u1), nibbles(u2));
    let mut acc: Option<Pt> = None;
    let mut i: u32 = 0;
    while i < 64 {
        let (a, b): (u32, u32) = ((*d1.at(i)).into(), (*d2.at(i)).into());
        acc = match acc {
            None => if a == 0 && b == 0 {
                None
            } else if b == 0 {
                Some(*gt.at(a - 1))
            } else if a == 0 {
                Some(*qt.at(b - 1))
            } else {
                Some(k1_add(*gt.at(a - 1), *qt.at(b - 1))?)
            },
            Some(t) => if a == 0 && b == 0 {
                Some(k1_dbl4(t)?)
            } else if b == 0 {
                Some(k1_dbl4_add(t, *gt.at(a - 1))?)
            } else if a == 0 {
                Some(k1_dbl4_add(t, *qt.at(b - 1))?)
            } else {
                Some(k1_dbl4_add2(t, *gt.at(a - 1), *qt.at(b - 1))?)
            },
        };
        i += 1;
    }
    acc
}

fn r1_modulus() -> CircuitModulus {
    TryInto::<_, CircuitModulus>::try_into([0xffffffffffffffffffffffff, 0x0, 0xffffffff00000001, 0x0]).unwrap()
}

/// j G for j = 1..15.
fn r1_gtable() -> Span<Pt> {
    array![
        Pt { x: u384 { limb0: 0x2deb33a0f4a13945d898c296, limb1: 0xf8bce6e563a440f277037d81, limb2: 0x6b17d1f2e12c4247, limb3: 0x0 }, y: u384 { limb0: 0x6b315ececbb6406837bf51f5, limb1: 0x8ee7eb4a7c0f9e162bce3357, limb2: 0x4fe342e2fe1a7f9b, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x77f21b35a60b48fc47669978, limb1: 0x8a52380304b51ac3c08969e2, limb2: 0x7cf27b188d034f7e, limb3: 0x0 }, y: u384 { limb0: 0x3ce982299e04b79d227873d1, limb1: 0x293d9ac69f7430dbba7dade6, limb2: 0x7775510db8ed040, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xefada985fb41661bc6e7fd6c, limb1: 0xc8f7ef951d4bf165e6c6b721, limb2: 0x5ecbe4d1a6330a44, limb3: 0x0 }, y: u384 { limb0: 0x384fb83d9a79b127a27d5032, limb1: 0x374b06ce1a64a2ecd82ab036, limb2: 0x8734640c4998ff7e, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x785596ef509302446b030852, limb1: 0xa02dde659ee62bd0031fe2db, limb2: 0xe2534a3532d08fbb, limb3: 0x0 }, y: u384 { limb0: 0xf30ee0055c42c23f184ed8c6, limb1: 0x19dfee5fda862d764efc96c3, limb2: 0xe0f1575a4c633cc7, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x1f5be52421554a0dc3d033ed, limb1: 0xd784c85608668fdfef8c82fd, limb2: 0x51590b7a515140d2, limb3: 0x0 }, y: u384 { limb0: 0xd4d80888d1d0bb44fda16da4, limb1: 0x8ae1bf36bf8a79260d012f00, limb2: 0xe0c17da8904a727d, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xebb215b4c6b0aae93c2291a9, limb1: 0x92d3242cb897dde3024c740d, limb2: 0xb01a172a76a4602c, limb3: 0x0 }, y: u384 { limb0: 0x1c7e16bdfd7c48538fc77fe2, limb1: 0x6fec0e2dfba703791c00f770, limb2: 0xe85c10743237dad5, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xa80fef5b300628703187b2a3, limb1: 0x25bb30667c01fb607ef9f8b8, limb2: 0x8e533b6fa0bf7b46, limb3: 0x0 }, y: u384 { limb0: 0xcb041b21c55e1a86c1f400b4, limb1: 0x6d069f83a6f5900053c73633, limb2: 0x73eb1dbde0331836, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xfce97dbb4dd9dc1db6fb393, limb1: 0x4042742d3ab54cadc1d23898, limb2: 0x62d9779dbee9b053, limb3: 0x0 }, y: u384 { limb0: 0xbbe76a78da540a6a0f09957e, limb1: 0x4ff15d771167cee0a2ed51f6, limb2: 0xad5accbd91e9d824, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x2c6df8b3d79e8a4b90949ee0, limb1: 0x878938d51d71f8729e0acb8c, limb2: 0xea68d7b6fedf0b71, limb3: 0x0 }, y: u384 { limb0: 0xa4de823fe85a224a4dd048fa, limb1: 0x87014a964a8ea0c84d714fea, limb2: 0x2a2744c972c9fce7, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x1c48306e4c36069404c5723f, limb1: 0x591214d1ea223fb545ca6c47, limb2: 0xcef66d6b2a3a993e, limb3: 0x0 }, y: u384 { limb0: 0xfe751eeeca34bbaa44af0773, limb1: 0x6e123cdd9d3b4c10590ded29, limb2: 0x878662a229aaae90, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x255048bf433391d374bc21d1, limb1: 0x638379db0c21cda16742ed0, limb2: 0x3ed113b7883b4c59, limb3: 0x0 }, y: u384 { limb0: 0x5e9889dae2f8eefce82a3740, limb1: 0x24c843afa4f4c68a090d04da, limb2: 0x9099209accc4c8a2, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xb2f82c99d500c5ee8624e3c4, limb1: 0x4626537320e5d55179983028, limb2: 0x741dd5bda817d95e, limb3: 0x0 }, y: u384 { limb0: 0x35ba5ca71995ff22cd4481d3, limb1: 0x567383554887b1548eeb912c, limb2: 0x770b46a9c385fdc, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x65ead58a98e15d9d46072c01, limb1: 0x61805df2d85ee2fc792e284b, limb2: 0x177c837ae0ac495a, limb3: 0x0 }, y: u384 { limb0: 0xa1fb4df39c43bbe2efc7bfd8, limb1: 0xa24091adb40f4e7226ee14c3, limb2: 0x63bb58cd4ebea558, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0x7a069c5e5709277324d2920b, limb1: 0x7a76647f4336df3cf126acbe, limb2: 0x54e77a001c3862b9, limb3: 0x0 }, y: u384 { limb0: 0x735090081ba7c82f60d0b375, limb1: 0x42121f8c05a2e7c37171ea77, limb2: 0xf599f1bb29f43175, limb3: 0x0 } },
        Pt { x: u384 { limb0: 0xde3a0ef163668c63e59b9d5f, limb1: 0xadfb378999888265ae03af92, limb2: 0xf0454dc6971abae7, limb3: 0x0 }, y: u384 { limb0: 0x75b5fa3f47e59cde0d034f36, limb1: 0x4e6594e51f9643e62a3b21ce, limb2: 0xb5b93ee3592e2d1f, limb3: 0x0 } },
    ]
        .span()
}

/// u1 G + u2 q on r1 for q on the curve, both scalars below n; None
/// when a step is exceptional (then the caller takes the exact path).
pub(crate) fn r1_mul2(u1: u256, u2: u256, q: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let gt = r1_gtable();
    let mut qt: Array<Pt> = array![q, r1_dbl(q)?];
    let mut j: u32 = 2;
    while j < 15 {
        qt.append(r1_add(*qt.at(j - 1), q)?);
        j += 1;
    }
    let (d1, d2) = (nibbles(u1), nibbles(u2));
    let mut acc: Option<Pt> = None;
    let mut i: u32 = 0;
    while i < 64 {
        let (a, b): (u32, u32) = ((*d1.at(i)).into(), (*d2.at(i)).into());
        acc = match acc {
            None => if a == 0 && b == 0 {
                None
            } else if b == 0 {
                Some(*gt.at(a - 1))
            } else if a == 0 {
                Some(*qt.at(b - 1))
            } else {
                Some(r1_add(*gt.at(a - 1), *qt.at(b - 1))?)
            },
            Some(t) => if a == 0 && b == 0 {
                Some(r1_dbl4(t)?)
            } else if b == 0 {
                Some(r1_dbl4_add(t, *gt.at(a - 1))?)
            } else if a == 0 {
                Some(r1_dbl4_add(t, *qt.at(b - 1))?)
            } else {
                Some(r1_dbl4_add2(t, *gt.at(a - 1), *qt.at(b - 1))?)
            },
        };
        i += 1;
    }
    acc
}

#[inline(never)]
fn k1_dbl(t: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(in1, in1);
    let g4 = circuit_inverse(g3);
    let g5 = circuit_mul(g2, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(in0, g8);
    let g10 = circuit_mul(g5, g9);
    let g11 = circuit_sub(g10, in1);
    let outputs = (g8, g11)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .done()
        .eval(k1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g8);
    let o1 = outputs.get_output(g11);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn k1_add(t: Pt, p: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_sub(in3, in1);
    let g1 = circuit_sub(in2, in0);
    let g2 = circuit_inverse(g1);
    let g3 = circuit_mul(g0, g2);
    let g4 = circuit_mul(g3, g3);
    let g5 = circuit_sub(g4, in0);
    let g6 = circuit_sub(g5, in2);
    let g7 = circuit_sub(in0, g6);
    let g8 = circuit_mul(g3, g7);
    let g9 = circuit_sub(g8, in1);
    let outputs = (g6, g9)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(p.x)
        .next(p.y)
        .done()
        .eval(k1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g9);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn k1_dbl4(t: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(in1, in1);
    let g4 = circuit_inverse(g3);
    let g5 = circuit_mul(g2, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(in0, g8);
    let g10 = circuit_mul(g5, g9);
    let g11 = circuit_sub(g10, in1);
    let g12 = circuit_mul(g8, g8);
    let g13 = circuit_add(g12, g12);
    let g14 = circuit_add(g13, g12);
    let g15 = circuit_add(g11, g11);
    let g16 = circuit_inverse(g15);
    let g17 = circuit_mul(g14, g16);
    let g18 = circuit_mul(g17, g17);
    let g19 = circuit_sub(g18, g8);
    let g20 = circuit_sub(g19, g8);
    let g21 = circuit_sub(g8, g20);
    let g22 = circuit_mul(g17, g21);
    let g23 = circuit_sub(g22, g11);
    let g24 = circuit_mul(g20, g20);
    let g25 = circuit_add(g24, g24);
    let g26 = circuit_add(g25, g24);
    let g27 = circuit_add(g23, g23);
    let g28 = circuit_inverse(g27);
    let g29 = circuit_mul(g26, g28);
    let g30 = circuit_mul(g29, g29);
    let g31 = circuit_sub(g30, g20);
    let g32 = circuit_sub(g31, g20);
    let g33 = circuit_sub(g20, g32);
    let g34 = circuit_mul(g29, g33);
    let g35 = circuit_sub(g34, g23);
    let g36 = circuit_mul(g32, g32);
    let g37 = circuit_add(g36, g36);
    let g38 = circuit_add(g37, g36);
    let g39 = circuit_add(g35, g35);
    let g40 = circuit_inverse(g39);
    let g41 = circuit_mul(g38, g40);
    let g42 = circuit_mul(g41, g41);
    let g43 = circuit_sub(g42, g32);
    let g44 = circuit_sub(g43, g32);
    let g45 = circuit_sub(g32, g44);
    let g46 = circuit_mul(g41, g45);
    let g47 = circuit_sub(g46, g35);
    let outputs = (g44, g47)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .done()
        .eval(k1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g44);
    let o1 = outputs.get_output(g47);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn k1_dbl4_add(t: Pt, p: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(in1, in1);
    let g4 = circuit_inverse(g3);
    let g5 = circuit_mul(g2, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(in0, g8);
    let g10 = circuit_mul(g5, g9);
    let g11 = circuit_sub(g10, in1);
    let g12 = circuit_mul(g8, g8);
    let g13 = circuit_add(g12, g12);
    let g14 = circuit_add(g13, g12);
    let g15 = circuit_add(g11, g11);
    let g16 = circuit_inverse(g15);
    let g17 = circuit_mul(g14, g16);
    let g18 = circuit_mul(g17, g17);
    let g19 = circuit_sub(g18, g8);
    let g20 = circuit_sub(g19, g8);
    let g21 = circuit_sub(g8, g20);
    let g22 = circuit_mul(g17, g21);
    let g23 = circuit_sub(g22, g11);
    let g24 = circuit_mul(g20, g20);
    let g25 = circuit_add(g24, g24);
    let g26 = circuit_add(g25, g24);
    let g27 = circuit_add(g23, g23);
    let g28 = circuit_inverse(g27);
    let g29 = circuit_mul(g26, g28);
    let g30 = circuit_mul(g29, g29);
    let g31 = circuit_sub(g30, g20);
    let g32 = circuit_sub(g31, g20);
    let g33 = circuit_sub(g20, g32);
    let g34 = circuit_mul(g29, g33);
    let g35 = circuit_sub(g34, g23);
    let g36 = circuit_mul(g32, g32);
    let g37 = circuit_add(g36, g36);
    let g38 = circuit_add(g37, g36);
    let g39 = circuit_add(g35, g35);
    let g40 = circuit_inverse(g39);
    let g41 = circuit_mul(g38, g40);
    let g42 = circuit_mul(g41, g41);
    let g43 = circuit_sub(g42, g32);
    let g44 = circuit_sub(g43, g32);
    let g45 = circuit_sub(g32, g44);
    let g46 = circuit_mul(g41, g45);
    let g47 = circuit_sub(g46, g35);
    let g48 = circuit_sub(in3, g47);
    let g49 = circuit_sub(in2, g44);
    let g50 = circuit_inverse(g49);
    let g51 = circuit_mul(g48, g50);
    let g52 = circuit_mul(g51, g51);
    let g53 = circuit_sub(g52, g44);
    let g54 = circuit_sub(g53, in2);
    let g55 = circuit_sub(g44, g54);
    let g56 = circuit_mul(g51, g55);
    let g57 = circuit_sub(g56, g47);
    let outputs = (g54, g57)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(p.x)
        .next(p.y)
        .done()
        .eval(k1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g54);
    let o1 = outputs.get_output(g57);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn k1_dbl4_add2(t: Pt, p: Pt, q: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(in1, in1);
    let g4 = circuit_inverse(g3);
    let g5 = circuit_mul(g2, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(in0, g8);
    let g10 = circuit_mul(g5, g9);
    let g11 = circuit_sub(g10, in1);
    let g12 = circuit_mul(g8, g8);
    let g13 = circuit_add(g12, g12);
    let g14 = circuit_add(g13, g12);
    let g15 = circuit_add(g11, g11);
    let g16 = circuit_inverse(g15);
    let g17 = circuit_mul(g14, g16);
    let g18 = circuit_mul(g17, g17);
    let g19 = circuit_sub(g18, g8);
    let g20 = circuit_sub(g19, g8);
    let g21 = circuit_sub(g8, g20);
    let g22 = circuit_mul(g17, g21);
    let g23 = circuit_sub(g22, g11);
    let g24 = circuit_mul(g20, g20);
    let g25 = circuit_add(g24, g24);
    let g26 = circuit_add(g25, g24);
    let g27 = circuit_add(g23, g23);
    let g28 = circuit_inverse(g27);
    let g29 = circuit_mul(g26, g28);
    let g30 = circuit_mul(g29, g29);
    let g31 = circuit_sub(g30, g20);
    let g32 = circuit_sub(g31, g20);
    let g33 = circuit_sub(g20, g32);
    let g34 = circuit_mul(g29, g33);
    let g35 = circuit_sub(g34, g23);
    let g36 = circuit_mul(g32, g32);
    let g37 = circuit_add(g36, g36);
    let g38 = circuit_add(g37, g36);
    let g39 = circuit_add(g35, g35);
    let g40 = circuit_inverse(g39);
    let g41 = circuit_mul(g38, g40);
    let g42 = circuit_mul(g41, g41);
    let g43 = circuit_sub(g42, g32);
    let g44 = circuit_sub(g43, g32);
    let g45 = circuit_sub(g32, g44);
    let g46 = circuit_mul(g41, g45);
    let g47 = circuit_sub(g46, g35);
    let g48 = circuit_sub(in3, g47);
    let g49 = circuit_sub(in2, g44);
    let g50 = circuit_inverse(g49);
    let g51 = circuit_mul(g48, g50);
    let g52 = circuit_mul(g51, g51);
    let g53 = circuit_sub(g52, g44);
    let g54 = circuit_sub(g53, in2);
    let g55 = circuit_sub(g44, g54);
    let g56 = circuit_mul(g51, g55);
    let g57 = circuit_sub(g56, g47);
    let g58 = circuit_sub(in5, g57);
    let g59 = circuit_sub(in4, g54);
    let g60 = circuit_inverse(g59);
    let g61 = circuit_mul(g58, g60);
    let g62 = circuit_mul(g61, g61);
    let g63 = circuit_sub(g62, g54);
    let g64 = circuit_sub(g63, in4);
    let g65 = circuit_sub(g54, g64);
    let g66 = circuit_mul(g61, g65);
    let g67 = circuit_sub(g66, g57);
    let outputs = (g64, g67)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(p.x)
        .next(p.y)
        .next(q.x)
        .next(q.y)
        .done()
        .eval(k1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g64);
    let o1 = outputs.get_output(g67);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn r1_dbl(t: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(g2, in2);
    let g4 = circuit_add(in1, in1);
    let g5 = circuit_inverse(g4);
    let g6 = circuit_mul(g3, g5);
    let g7 = circuit_mul(g6, g6);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(g8, in0);
    let g10 = circuit_sub(in0, g9);
    let g11 = circuit_mul(g6, g10);
    let g12 = circuit_sub(g11, in1);
    let outputs = (g9, g12)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0xfffffffffffffffffffffffc, limb1: 0x0, limb2: 0xffffffff00000001, limb3: 0x0 })
        .done()
        .eval(r1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g9);
    let o1 = outputs.get_output(g12);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn r1_add(t: Pt, p: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_sub(in3, in1);
    let g1 = circuit_sub(in2, in0);
    let g2 = circuit_inverse(g1);
    let g3 = circuit_mul(g0, g2);
    let g4 = circuit_mul(g3, g3);
    let g5 = circuit_sub(g4, in0);
    let g6 = circuit_sub(g5, in2);
    let g7 = circuit_sub(in0, g6);
    let g8 = circuit_mul(g3, g7);
    let g9 = circuit_sub(g8, in1);
    let outputs = (g6, g9)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(p.x)
        .next(p.y)
        .done()
        .eval(r1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g9);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn r1_dbl4(t: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(g2, in2);
    let g4 = circuit_add(in1, in1);
    let g5 = circuit_inverse(g4);
    let g6 = circuit_mul(g3, g5);
    let g7 = circuit_mul(g6, g6);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(g8, in0);
    let g10 = circuit_sub(in0, g9);
    let g11 = circuit_mul(g6, g10);
    let g12 = circuit_sub(g11, in1);
    let g13 = circuit_mul(g9, g9);
    let g14 = circuit_add(g13, g13);
    let g15 = circuit_add(g14, g13);
    let g16 = circuit_add(g15, in2);
    let g17 = circuit_add(g12, g12);
    let g18 = circuit_inverse(g17);
    let g19 = circuit_mul(g16, g18);
    let g20 = circuit_mul(g19, g19);
    let g21 = circuit_sub(g20, g9);
    let g22 = circuit_sub(g21, g9);
    let g23 = circuit_sub(g9, g22);
    let g24 = circuit_mul(g19, g23);
    let g25 = circuit_sub(g24, g12);
    let g26 = circuit_mul(g22, g22);
    let g27 = circuit_add(g26, g26);
    let g28 = circuit_add(g27, g26);
    let g29 = circuit_add(g28, in2);
    let g30 = circuit_add(g25, g25);
    let g31 = circuit_inverse(g30);
    let g32 = circuit_mul(g29, g31);
    let g33 = circuit_mul(g32, g32);
    let g34 = circuit_sub(g33, g22);
    let g35 = circuit_sub(g34, g22);
    let g36 = circuit_sub(g22, g35);
    let g37 = circuit_mul(g32, g36);
    let g38 = circuit_sub(g37, g25);
    let g39 = circuit_mul(g35, g35);
    let g40 = circuit_add(g39, g39);
    let g41 = circuit_add(g40, g39);
    let g42 = circuit_add(g41, in2);
    let g43 = circuit_add(g38, g38);
    let g44 = circuit_inverse(g43);
    let g45 = circuit_mul(g42, g44);
    let g46 = circuit_mul(g45, g45);
    let g47 = circuit_sub(g46, g35);
    let g48 = circuit_sub(g47, g35);
    let g49 = circuit_sub(g35, g48);
    let g50 = circuit_mul(g45, g49);
    let g51 = circuit_sub(g50, g38);
    let outputs = (g48, g51)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0xfffffffffffffffffffffffc, limb1: 0x0, limb2: 0xffffffff00000001, limb3: 0x0 })
        .done()
        .eval(r1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g48);
    let o1 = outputs.get_output(g51);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn r1_dbl4_add(t: Pt, p: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(g2, in2);
    let g4 = circuit_add(in1, in1);
    let g5 = circuit_inverse(g4);
    let g6 = circuit_mul(g3, g5);
    let g7 = circuit_mul(g6, g6);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(g8, in0);
    let g10 = circuit_sub(in0, g9);
    let g11 = circuit_mul(g6, g10);
    let g12 = circuit_sub(g11, in1);
    let g13 = circuit_mul(g9, g9);
    let g14 = circuit_add(g13, g13);
    let g15 = circuit_add(g14, g13);
    let g16 = circuit_add(g15, in2);
    let g17 = circuit_add(g12, g12);
    let g18 = circuit_inverse(g17);
    let g19 = circuit_mul(g16, g18);
    let g20 = circuit_mul(g19, g19);
    let g21 = circuit_sub(g20, g9);
    let g22 = circuit_sub(g21, g9);
    let g23 = circuit_sub(g9, g22);
    let g24 = circuit_mul(g19, g23);
    let g25 = circuit_sub(g24, g12);
    let g26 = circuit_mul(g22, g22);
    let g27 = circuit_add(g26, g26);
    let g28 = circuit_add(g27, g26);
    let g29 = circuit_add(g28, in2);
    let g30 = circuit_add(g25, g25);
    let g31 = circuit_inverse(g30);
    let g32 = circuit_mul(g29, g31);
    let g33 = circuit_mul(g32, g32);
    let g34 = circuit_sub(g33, g22);
    let g35 = circuit_sub(g34, g22);
    let g36 = circuit_sub(g22, g35);
    let g37 = circuit_mul(g32, g36);
    let g38 = circuit_sub(g37, g25);
    let g39 = circuit_mul(g35, g35);
    let g40 = circuit_add(g39, g39);
    let g41 = circuit_add(g40, g39);
    let g42 = circuit_add(g41, in2);
    let g43 = circuit_add(g38, g38);
    let g44 = circuit_inverse(g43);
    let g45 = circuit_mul(g42, g44);
    let g46 = circuit_mul(g45, g45);
    let g47 = circuit_sub(g46, g35);
    let g48 = circuit_sub(g47, g35);
    let g49 = circuit_sub(g35, g48);
    let g50 = circuit_mul(g45, g49);
    let g51 = circuit_sub(g50, g38);
    let g52 = circuit_sub(in4, g51);
    let g53 = circuit_sub(in3, g48);
    let g54 = circuit_inverse(g53);
    let g55 = circuit_mul(g52, g54);
    let g56 = circuit_mul(g55, g55);
    let g57 = circuit_sub(g56, g48);
    let g58 = circuit_sub(g57, in3);
    let g59 = circuit_sub(g48, g58);
    let g60 = circuit_mul(g55, g59);
    let g61 = circuit_sub(g60, g51);
    let outputs = (g58, g61)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0xfffffffffffffffffffffffc, limb1: 0x0, limb2: 0xffffffff00000001, limb3: 0x0 })
        .next(p.x)
        .next(p.y)
        .done()
        .eval(r1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g58);
    let o1 = outputs.get_output(g61);
    Some(Pt { x: o0, y: o1 })
}
#[inline(never)]
fn r1_dbl4_add2(t: Pt, p: Pt, q: Pt) -> Option<Pt> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_add(g0, g0);
    let g2 = circuit_add(g1, g0);
    let g3 = circuit_add(g2, in2);
    let g4 = circuit_add(in1, in1);
    let g5 = circuit_inverse(g4);
    let g6 = circuit_mul(g3, g5);
    let g7 = circuit_mul(g6, g6);
    let g8 = circuit_sub(g7, in0);
    let g9 = circuit_sub(g8, in0);
    let g10 = circuit_sub(in0, g9);
    let g11 = circuit_mul(g6, g10);
    let g12 = circuit_sub(g11, in1);
    let g13 = circuit_mul(g9, g9);
    let g14 = circuit_add(g13, g13);
    let g15 = circuit_add(g14, g13);
    let g16 = circuit_add(g15, in2);
    let g17 = circuit_add(g12, g12);
    let g18 = circuit_inverse(g17);
    let g19 = circuit_mul(g16, g18);
    let g20 = circuit_mul(g19, g19);
    let g21 = circuit_sub(g20, g9);
    let g22 = circuit_sub(g21, g9);
    let g23 = circuit_sub(g9, g22);
    let g24 = circuit_mul(g19, g23);
    let g25 = circuit_sub(g24, g12);
    let g26 = circuit_mul(g22, g22);
    let g27 = circuit_add(g26, g26);
    let g28 = circuit_add(g27, g26);
    let g29 = circuit_add(g28, in2);
    let g30 = circuit_add(g25, g25);
    let g31 = circuit_inverse(g30);
    let g32 = circuit_mul(g29, g31);
    let g33 = circuit_mul(g32, g32);
    let g34 = circuit_sub(g33, g22);
    let g35 = circuit_sub(g34, g22);
    let g36 = circuit_sub(g22, g35);
    let g37 = circuit_mul(g32, g36);
    let g38 = circuit_sub(g37, g25);
    let g39 = circuit_mul(g35, g35);
    let g40 = circuit_add(g39, g39);
    let g41 = circuit_add(g40, g39);
    let g42 = circuit_add(g41, in2);
    let g43 = circuit_add(g38, g38);
    let g44 = circuit_inverse(g43);
    let g45 = circuit_mul(g42, g44);
    let g46 = circuit_mul(g45, g45);
    let g47 = circuit_sub(g46, g35);
    let g48 = circuit_sub(g47, g35);
    let g49 = circuit_sub(g35, g48);
    let g50 = circuit_mul(g45, g49);
    let g51 = circuit_sub(g50, g38);
    let g52 = circuit_sub(in4, g51);
    let g53 = circuit_sub(in3, g48);
    let g54 = circuit_inverse(g53);
    let g55 = circuit_mul(g52, g54);
    let g56 = circuit_mul(g55, g55);
    let g57 = circuit_sub(g56, g48);
    let g58 = circuit_sub(g57, in3);
    let g59 = circuit_sub(g48, g58);
    let g60 = circuit_mul(g55, g59);
    let g61 = circuit_sub(g60, g51);
    let g62 = circuit_sub(in6, g61);
    let g63 = circuit_sub(in5, g58);
    let g64 = circuit_inverse(g63);
    let g65 = circuit_mul(g62, g64);
    let g66 = circuit_mul(g65, g65);
    let g67 = circuit_sub(g66, g58);
    let g68 = circuit_sub(g67, in5);
    let g69 = circuit_sub(g58, g68);
    let g70 = circuit_mul(g65, g69);
    let g71 = circuit_sub(g70, g61);
    let outputs = (g68, g71)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0xfffffffffffffffffffffffc, limb1: 0x0, limb2: 0xffffffff00000001, limb3: 0x0 })
        .next(p.x)
        .next(p.y)
        .next(q.x)
        .next(q.y)
        .done()
        .eval(r1_modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g68);
    let o1 = outputs.get_output(g71);
    Some(Pt { x: o0, y: o1 })
}
}
// END ecdsa
