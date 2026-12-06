//! RIPEMD-160 (precompile 0x03), from the specification (Dobbertin,
//! Bosselaers, Preneel 1996). Pure u32 arithmetic: Starknet has no syscall.
//! Tested against revm and the specification's test vectors.

use core::num::traits::WrappingAdd;
use super::bytes::{self, Bytes};

/// Rotate left by n (1..31), given m = 2^n: x * m split at bit 32, halves
/// added (they do not overlap).
#[inline(always)]
fn rol(x: u32, m: u64) -> u32 {
    let w: u64 = x.into() * m;
    let (hi, lo) = DivRem::div_rem(w, 0x100000000);
    (lo + hi).try_into().unwrap()
}

/// 2^n for n < 32.
fn pow2() -> Span<u64> {
    array![
        0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000, 0x8000,
        0x10000, 0x20000, 0x40000, 0x80000, 0x100000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x2000000,
        0x4000000, 0x8000000, 0x10000000, 0x20000000, 0x40000000, 0x80000000,
    ]
        .span()
}

fn f(j: u32, x: u32, y: u32, z: u32) -> u32 {
    if j < 16 {
        x ^ y ^ z
    } else if j < 32 {
        (x & y) | (~x & z)
    } else if j < 48 {
        (x | ~y) ^ z
    } else if j < 64 {
        (x & z) | (y & ~z)
    } else {
        x ^ (y | ~z)
    }
}

fn k_left(j: u32) -> u32 {
    if j < 16 {
        0
    } else if j < 32 {
        0x5a827999
    } else if j < 48 {
        0x6ed9eba1
    } else if j < 64 {
        0x8f1bbcdc
    } else {
        0xa953fd4e
    }
}

fn k_right(j: u32) -> u32 {
    if j < 16 {
        0x50a28be6
    } else if j < 32 {
        0x5c4dd124
    } else if j < 48 {
        0x6d703ef3
    } else if j < 64 {
        0x7a6d76e9
    } else {
        0
    }
}

fn tables() -> (Span<u32>, Span<u32>, Span<u32>, Span<u32>) {
    let r = array![
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
        3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
        1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
        4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
    ];
    let rr = array![
        5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
        6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
        15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
        8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
        12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
    ];
    let s = array![
        11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
        7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
        11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
        11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
        9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
    ];
    let ss = array![
        8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
        9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
        9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
        15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
        8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
    ];
    (r.span(), rr.span(), s.span(), ss.span())
}

/// The padded message: data, 0x80, zeros to 56 mod 64, bit length (LE u64).
fn padded(input: @Bytes) -> Array<u8> {
    let mut m: Array<u8> = array![];
    let n = input.len;
    let mut i = 0;
    while i < n {
        m.append(bytes::byte_at(input, i));
        i += 1;
    }
    m.append(0x80);
    while m.len() % 64 != 56 {
        m.append(0);
    }
    let mut bits: u64 = n.into() * 8;
    let mut k: u32 = 0;
    while k < 8 {
        m.append((bits % 0x100).try_into().unwrap());
        bits /= 0x100;
        k += 1;
    }
    m
}

/// ripemd160(input) as a word: 12 zero bytes, then the 20-byte digest.
pub fn ripemd160(input: @Bytes) -> Bytes {
    core::internal::revoke_ap_tracking();
    let m = padded(input);
    let pw = pow2();
    let (r, rr, s, ss) = tables();
    let mut h0: u32 = 0x67452301;
    let mut h1: u32 = 0xefcdab89;
    let mut h2: u32 = 0x98badcfe;
    let mut h3: u32 = 0x10325476;
    let mut h4: u32 = 0xc3d2e1f0;
    let mut off = 0;
    while off < m.len() {
        let mut x: Array<u32> = array![];
        let mut w = 0;
        while w < 16 {
            let b = off + 4 * w;
            let v: u32 = (*m[b]).into()
                + (*m[b + 1]).into() * 0x100
                + (*m[b + 2]).into() * 0x10000
                + (*m[b + 3]).into() * 0x1000000;
            x.append(v);
            w += 1;
        }
        let x = x.span();
        let (mut a, mut b, mut c, mut d, mut e) = (h0, h1, h2, h3, h4);
        let (mut a2, mut b2, mut c2, mut d2, mut e2) = (h0, h1, h2, h3, h4);
        let mut j = 0;
        while j < 80 {
            let t = rol(a.wrapping_add(f(j, b, c, d)).wrapping_add(*x[*r[j]]).wrapping_add(k_left(j)), *pw[*s[j]])
                .wrapping_add(e);
            a = e;
            e = d;
            d = rol(c, 0x400);
            c = b;
            b = t;
            let t2 = rol(
                a2.wrapping_add(f(79 - j, b2, c2, d2)).wrapping_add(*x[*rr[j]]).wrapping_add(k_right(j)), *pw[*ss[j]],
            )
                .wrapping_add(e2);
            a2 = e2;
            e2 = d2;
            d2 = rol(c2, 0x400);
            c2 = b2;
            b2 = t2;
            j += 1;
        }
        let t = h1.wrapping_add(c).wrapping_add(d2);
        h1 = h2.wrapping_add(d).wrapping_add(e2);
        h2 = h3.wrapping_add(e).wrapping_add(a2);
        h3 = h4.wrapping_add(a).wrapping_add(b2);
        h4 = h0.wrapping_add(b).wrapping_add(c2);
        h0 = t;
        off += 64;
    }
    let mut out = bytes::builder();
    let mut z: u32 = 0;
    while z < 12 {
        bytes::push(ref out, 0);
        z += 1;
    }
    for h in array![h0, h1, h2, h3, h4] {
        let mut v = h;
        let mut q: u32 = 0;
        while q < 4 {
            bytes::push(ref out, (v % 0x100).try_into().unwrap());
            v /= 0x100;
            q += 1;
        }
    }
    bytes::finish(out)
}
