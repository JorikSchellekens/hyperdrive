//! EVM precompiles (HD0168): 0x01 ecrecover, 0x02 sha256, 0x03 ripemd160,
//! 0x04 identity, 0x05 modexp (moduli up to 32 bytes), 0x06 ecAdd and 0x07
//! ecMul on bn254 (rt::bn254), 0x08 the bn254 pairing check (rt::pairing),
//! 0x09 blake2f, 0x0a KZG point evaluation and 0x0b..0x11 bls12-381
//! (rt::bls), 0x100 P256VERIFY (secp256r1 syscalls).

use starknet::secp256_trait::{Signature, recover_public_key};
use starknet::secp256k1::Secp256k1Point;
use starknet::secp256r1::Secp256r1Point;
use starknet::secp256_trait::{Secp256PointTrait, Secp256Trait};
use starknet::SyscallResultTrait;
use core::math::{u256_inv_mod, u256_mul_mod_n};
use starknet::eth_signature::public_key_point_to_eth_address;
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

/// Precompile `addr` on `input`, run in its shared class (class_of) by
/// library call: `run` below, with the same result.
pub fn call(addr: u256, input: @Bytes) -> Option<Bytes> {
    let registry: starknet::ContractAddress = super::alias::registry().try_into().unwrap();
    let class = *starknet::syscalls::call_contract_syscall(registry, selector!("class_of"), array![class_of(addr)].span())
        .unwrap_syscall()[0];
    assert(class != 0, 'hd: precompiles not declared');
    let enc = bytes::to_felts(input);
    let mut args = array![addr.low.into(), addr.high.into(), enc.len().into()];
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
pub fn run(addr: u256, input: @Bytes) -> Option<Bytes> {
    if class_of(addr) == CLASS_BLS {
        run_bls(addr, input)
    } else {
        run_misc(addr, input)
    }
}

/// The precompiles of HdPrecompilesBls: 0x0a..0x11.
pub fn run_bls(addr: u256, input: @Bytes) -> Option<Bytes> {
    if addr == 0x0a {
        return super::bls::kzg(input);
    }
    if addr == 0x0b {
        return super::bls::g1add(input);
    }
    if addr == 0x0c {
        return super::bls::g1msm(input);
    }
    if addr == 0x0d {
        return super::bls::g2add(input);
    }
    if addr == 0x0e {
        return super::bls::g2msm(input);
    }
    if addr == 0x0f {
        return super::bls::pairing(input);
    }
    if addr == 0x10 {
        return super::bls::map_fp_to_g1(input);
    }
    if addr == 0x11 {
        return super::bls::map_fp2_to_g2(input);
    }
    core::panics::panic(array!['hd: precompile class mismatch', addr.low.into()])
}

/// The precompiles of HdPrecompiles: 0x01..0x09 and 0x100.
pub fn run_misc(addr: u256, input: @Bytes) -> Option<Bytes> {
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
        return super::pairing::pairing(input);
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

/// ecrecover(hash, v, r, s) -> the signer's address as a word, or empty
/// output if v is not 27 or 28 or the signature does not recover.
fn ecrecover(input: @Bytes) -> Bytes {
    let hash = word(input, 0);
    let v = word(input, 1);
    let r = word(input, 2);
    let s = word(input, 3);
    if v != 27 && v != 28 {
        return bytes::empty();
    }
    let sig = Signature { r, s, y_parity: v == 28 };
    match recover_public_key::<Secp256k1Point>(hash, sig) {
        Some(p) => {
            let a: felt252 = public_key_point_to_eth_address(p).into();
            one_word(a.into())
        },
        None => bytes::empty(),
    }
}

const P256_P: u256 = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff;
const P256_N: u256 = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551;

/// P256VERIFY (EIP-7951): input h, r, s, qx, qy (32 bytes each). A 32-byte 1
/// if r, s are in [1, n), Q is a point on secp256r1 (not infinity) and the
/// x coordinate of h/s G + r/s Q is r mod n; empty output otherwise. The
/// call itself always succeeds.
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
    let g = Secp256Trait::<Secp256r1Point>::get_generator_point();
    let sum = g.mul(u1).unwrap_syscall().add(q.mul(u2).unwrap_syscall()).unwrap_syscall();
    let (x, y) = sum.get_coordinates().unwrap_syscall();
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

/// modexp (EIP-198): header (len B, len E, len M), then B, E, M big-endian,
/// all read zero-padded. Output: B^E mod M as len(M) bytes (0 when M = 0).
/// Moduli longer than 32 bytes (RSA-sized) fail with an error.
fn modexp(input: @Bytes) -> Bytes {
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
    // The modulus: ml big-endian bytes.
    let mut m: u256 = 0;
    let mut i = 0;
    while i < ml {
        m = m * 256 + bytes::byte_at(input, mod_at + i).into();
        i += 1;
    }
    let mut r: u256 = 0;
    if m > 1 {
        let n: NonZero<u256> = m.try_into().unwrap();
        // Base mod m, by Horner's rule over its bytes.
        let mut b: u256 = 0;
        let mut i = 0;
        while i < bl {
            let byte: u256 = bytes::byte_at(input, base_at + i).into();
            b = addmod(core::math::u256_mul_mod_n(b, 256, n), byte % m, m);
            i += 1;
        }
        // Square and multiply, most significant exponent bit first.
        r = 1;
        let mut i = 0;
        while i < el {
            let mut byte: u256 = bytes::byte_at(input, exp_at + i).into();
            let mut bit: u256 = 128;
            while bit != 0 {
                r = core::math::u256_mul_mod_n(r, r, n);
                if byte >= bit {
                    byte -= bit;
                    r = core::math::u256_mul_mod_n(r, b, n);
                }
                bit /= 2;
            }
            i += 1;
        }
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
