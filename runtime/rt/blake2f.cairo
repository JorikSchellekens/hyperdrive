//! BLAKE2b compression function F: precompile 0x09 (EIP-152, RFC 7693).
//! Pure u64 arithmetic: Starknet has no syscall. Tested against revm and
//! EIP-152's test vectors.

use core::dict::Felt252Dict;
use core::num::traits::WrappingAdd;
use super::bytes::{self, Bytes};

/// Rotate right by `n` (1..63).
fn rotr(x: u64, n: u32) -> u64 {
    let mut p: u128 = 1;
    let mut i = 0;
    while i < 64 - n {
        p *= 2;
        i += 1;
    }
    let w: u128 = x.into() * p;
    let lo: u128 = w % 0x10000000000000000;
    let hi: u128 = w / 0x10000000000000000;
    (lo | hi).try_into().unwrap()
}

fn iv() -> Span<u64> {
    array![
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ]
        .span()
}

fn sigma() -> Span<u32> {
    array![
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3,
        11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4,
        7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8,
        9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13,
        2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9,
        12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11,
        13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10,
        6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5,
        10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0,
    ]
        .span()
}

/// Little-endian u64 at byte offset `off`.
fn le64(input: @Bytes, off: u32) -> u64 {
    let mut v: u64 = 0;
    let mut i: u32 = 8;
    while i > 0 {
        i -= 1;
        v = v * 0x100 + bytes::byte_at(input, off + i).into();
    }
    v
}

fn g(ref v: Felt252Dict<u64>, a: felt252, b: felt252, c: felt252, d: felt252, x: u64, y: u64) {
    v.insert(a, v.get(a).wrapping_add(v.get(b)).wrapping_add(x));
    v.insert(d, rotr(v.get(d) ^ v.get(a), 32));
    v.insert(c, v.get(c).wrapping_add(v.get(d)));
    v.insert(b, rotr(v.get(b) ^ v.get(c), 24));
    v.insert(a, v.get(a).wrapping_add(v.get(b)).wrapping_add(y));
    v.insert(d, rotr(v.get(d) ^ v.get(a), 16));
    v.insert(c, v.get(c).wrapping_add(v.get(d)));
    v.insert(b, rotr(v.get(b) ^ v.get(c), 63));
}

/// F(rounds, h, m, t, f): None unless the input is exactly 213 bytes with
/// f in {0, 1} (the precompile then fails, as on the EVM).
pub fn blake2f(input: @Bytes) -> Option<Bytes> {
    let len: u32 = input.len;
    if len != 213 {
        return None;
    }
    let f = bytes::byte_at(input, 212);
    if f > 1 {
        return None;
    }
    let mut rounds: u32 = 0;
    let mut i: u32 = 0;
    while i < 4 {
        rounds = rounds * 0x100 + bytes::byte_at(input, i).into();
        i += 1;
    }
    let mut h: Array<u64> = array![];
    let mut m: Array<u64> = array![];
    let mut k: u32 = 0;
    while k < 8 {
        h.append(le64(input, 4 + 8 * k));
        k += 1;
    }
    let mut k: u32 = 0;
    while k < 16 {
        m.append(le64(input, 68 + 8 * k));
        k += 1;
    }
    let (h, m) = (h.span(), m.span());
    let iv = iv();
    let mut v: Felt252Dict<u64> = Default::default();
    let mut k: u32 = 0;
    while k < 8 {
        v.insert(k.into(), *h[k]);
        v.insert((k + 8).into(), *iv[k]);
        k += 1;
    }
    v.insert(12, v.get(12) ^ le64(input, 196));
    v.insert(13, v.get(13) ^ le64(input, 204));
    if f == 1 {
        v.insert(14, ~v.get(14));
    }
    let sg = sigma();
    let mut r: u32 = 0;
    while r < rounds {
        let s = sg.slice(16 * (r % 10), 16);
        g(ref v, 0, 4, 8, 12, *m[*s[0]], *m[*s[1]]);
        g(ref v, 1, 5, 9, 13, *m[*s[2]], *m[*s[3]]);
        g(ref v, 2, 6, 10, 14, *m[*s[4]], *m[*s[5]]);
        g(ref v, 3, 7, 11, 15, *m[*s[6]], *m[*s[7]]);
        g(ref v, 0, 5, 10, 15, *m[*s[8]], *m[*s[9]]);
        g(ref v, 1, 6, 11, 12, *m[*s[10]], *m[*s[11]]);
        g(ref v, 2, 7, 8, 13, *m[*s[12]], *m[*s[13]]);
        g(ref v, 3, 4, 9, 14, *m[*s[14]], *m[*s[15]]);
        r += 1;
    }
    let mut out = bytes::builder();
    let mut k: u32 = 0;
    while k < 8 {
        let mut w = *h[k] ^ v.get(k.into()) ^ v.get((k + 8).into());
        let mut q: u32 = 0;
        while q < 8 {
            bytes::push(ref out, (w % 0x100).try_into().unwrap());
            w /= 0x100;
            q += 1;
        }
        k += 1;
    }
    Some(bytes::finish(out))
}
