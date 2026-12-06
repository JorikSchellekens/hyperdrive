//! BLAKE2b compression function F: precompile 0x09 (EIP-152, RFC 7693).
//! Pure u64 arithmetic: Starknet has no syscall. Tested against revm and
//! EIP-152's test vectors.
//!
//! The working vector lives in sixteen locals (no dictionary); rotations
//! are one u128 product and one division by 2^64; input and output words
//! are little-endian, read and written 16 bytes at a time with
//! u128_byte_reverse.

use core::integer::u128_byte_reverse;
use core::num::traits::WrappingAdd;
use super::bytes::{self, Bytes};

const POW64: NonZero<u128> = 0x10000000000000000;

/// Rotate right by n, given m = 2^(64 - n): x * m split at bit 64, halves
/// added (they do not overlap).
#[inline(always)]
fn rotr(x: u64, m: u128) -> u64 {
    let w: u128 = x.into() * m;
    let (hi, lo) = DivRem::div_rem(w, POW64);
    (hi + lo).try_into().unwrap()
}

/// The mixing function G on (a, b, c, d) with message words x, y. Not
/// inlined: eight copies per round would put the precompile class over the
/// class size limit.
#[inline(never)]
fn g(a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
    let a = a.wrapping_add(b).wrapping_add(x);
    let d = rotr(d ^ a, 0x100000000); // >>> 32
    let c = c.wrapping_add(d);
    let b = rotr(b ^ c, 0x10000000000); // >>> 24
    let a = a.wrapping_add(b).wrapping_add(y);
    let d = rotr(d ^ a, 0x1000000000000); // >>> 16
    let c = c.wrapping_add(d);
    let b = rotr(b ^ c, 2); // >>> 63
    (a, b, c, d)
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

/// The two little-endian u64 words of the 16 bytes at `off`.
fn le_pair(input: @Bytes, off: u32) -> (u64, u64) {
    let (hi, lo) = DivRem::div_rem(u128_byte_reverse(bytes::chunk_at(input, off)), POW64);
    (lo.try_into().unwrap(), hi.try_into().unwrap())
}

/// The 16 bytes of two words, each little-endian.
fn le_chunk(a: u64, b: u64) -> u128 {
    let a: u128 = a.into();
    let b: u128 = b.into();
    u128_byte_reverse(a + b * 0x10000000000000000)
}

/// F(rounds, h, m, t, f): None unless the input is exactly 213 bytes with
/// f in {0, 1} (the precompile then fails, as on the EVM).
pub fn blake2f(input: @Bytes) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len != 213 {
        return None;
    }
    let f = bytes::byte_at(input, 212);
    if f > 1 {
        return None;
    }
    let rounds: u128 = bytes::chunk_at(input, 0) / 0x1000000000000000000000000;
    let (h0, h1) = le_pair(input, 4);
    let (h2, h3) = le_pair(input, 20);
    let (h4, h5) = le_pair(input, 36);
    let (h6, h7) = le_pair(input, 52);
    let mut m: Array<u64> = array![];
    let mut k: u32 = 0;
    while k < 8 {
        let (a, b) = le_pair(input, 68 + 16 * k);
        m.append(a);
        m.append(b);
        k += 1;
    }
    let m = m.span();
    let (t0, t1) = le_pair(input, 196);
    let (mut v0, mut v1, mut v2, mut v3, mut v4, mut v5, mut v6, mut v7) = (h0, h1, h2, h3, h4, h5, h6, h7);
    let (mut v8, mut v9, mut v10, mut v11): (u64, u64, u64, u64) = (
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    );
    let mut v12: u64 = 0x510e527fade682d1 ^ t0;
    let mut v13: u64 = 0x9b05688c2b3e6c1f ^ t1;
    let mut v14: u64 = if f == 1 { ~0x1f83d9abfb41bd6b } else { 0x1f83d9abfb41bd6b };
    let mut v15: u64 = 0x5be0cd19137e2179;
    let sg = sigma();
    let mut r: u128 = 0;
    let mut row: u32 = 0;
    while r < rounds {
        let s = sg.slice(16 * row, 16);
        let (a, b, c, d) = g(v0, v4, v8, v12, *m[*s[0]], *m[*s[1]]);
        v0 = a;
        v4 = b;
        v8 = c;
        v12 = d;
        let (a, b, c, d) = g(v1, v5, v9, v13, *m[*s[2]], *m[*s[3]]);
        v1 = a;
        v5 = b;
        v9 = c;
        v13 = d;
        let (a, b, c, d) = g(v2, v6, v10, v14, *m[*s[4]], *m[*s[5]]);
        v2 = a;
        v6 = b;
        v10 = c;
        v14 = d;
        let (a, b, c, d) = g(v3, v7, v11, v15, *m[*s[6]], *m[*s[7]]);
        v3 = a;
        v7 = b;
        v11 = c;
        v15 = d;
        let (a, b, c, d) = g(v0, v5, v10, v15, *m[*s[8]], *m[*s[9]]);
        v0 = a;
        v5 = b;
        v10 = c;
        v15 = d;
        let (a, b, c, d) = g(v1, v6, v11, v12, *m[*s[10]], *m[*s[11]]);
        v1 = a;
        v6 = b;
        v11 = c;
        v12 = d;
        let (a, b, c, d) = g(v2, v7, v8, v13, *m[*s[12]], *m[*s[13]]);
        v2 = a;
        v7 = b;
        v8 = c;
        v13 = d;
        let (a, b, c, d) = g(v3, v4, v9, v14, *m[*s[14]], *m[*s[15]]);
        v3 = a;
        v4 = b;
        v9 = c;
        v14 = d;
        r += 1;
        row = if row == 9 { 0 } else { row + 1 };
    }
    let mut out = bytes::builder();
    bytes::push_chunk(ref out, le_chunk(h0 ^ v0 ^ v8, h1 ^ v1 ^ v9));
    bytes::push_chunk(ref out, le_chunk(h2 ^ v2 ^ v10, h3 ^ v3 ^ v11));
    bytes::push_chunk(ref out, le_chunk(h4 ^ v4 ^ v12, h5 ^ v5 ^ v13));
    bytes::push_chunk(ref out, le_chunk(h6 ^ v6 ^ v14, h7 ^ v7 ^ v15));
    Some(bytes::finish(out))
}
