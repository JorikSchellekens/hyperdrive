//! alt_bn128 (bn254) point addition and scalar multiplication: precompiles
//! 0x06 and 0x07 (EIP-196). Curve y^2 = x^3 + 3 over F_p; (0, 0) is the
//! point at infinity. Affine arithmetic with u256 modular operations
//! (inverses through the corelib's hinted u256_inv_mod). Tested against revm.

use core::math::{u256_div_mod_n, u256_mul_mod_n};
use super::bytes::{self, Bytes};

const P: u256 = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47;

fn n() -> NonZero<u256> {
    P.try_into().unwrap()
}

fn mul(a: u256, b: u256) -> u256 {
    u256_mul_mod_n(a, b, n())
}

/// a + b mod P for a, b < P (P < 2^254, so the sum cannot overflow).
fn add(a: u256, b: u256) -> u256 {
    let s = a + b;
    if s >= P { s - P } else { s }
}

fn sub(a: u256, b: u256) -> u256 {
    if a >= b { a - b } else { a + (P - b) }
}

fn div(a: u256, b: u256) -> u256 {
    u256_div_mod_n(a, b, n()).unwrap()
}

/// A point from input words, or None if a coordinate is not below P or the
/// point is not on the curve (the precompile then fails).
fn point(x: u256, y: u256) -> Option<(u256, u256)> {
    if x >= P || y >= P {
        return None;
    }
    if x == 0 && y == 0 {
        return Some((0, 0));
    }
    if mul(y, y) != add(mul(mul(x, x), x), 3) {
        return None;
    }
    Some((x, y))
}

fn double(p: (u256, u256)) -> (u256, u256) {
    let (x, y) = p;
    if y == 0 {
        return (0, 0);
    }
    let l = div(mul(3, mul(x, x)), add(y, y));
    let x3 = sub(sub(mul(l, l), x), x);
    (x3, sub(mul(l, sub(x, x3)), y))
}

fn plus(p: (u256, u256), q: (u256, u256)) -> (u256, u256) {
    let (x1, y1) = p;
    let (x2, y2) = q;
    if x1 == 0 && y1 == 0 {
        return q;
    }
    if x2 == 0 && y2 == 0 {
        return p;
    }
    if x1 == x2 {
        if y1 == y2 {
            return double(p);
        }
        return (0, 0);
    }
    let l = div(sub(y2, y1), sub(x2, x1));
    let x3 = sub(sub(mul(l, l), x1), x2);
    (x3, sub(mul(l, sub(x1, x3)), y1))
}

fn encode(p: (u256, u256)) -> Bytes {
    let (x, y) = p;
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, x.high);
    bytes::push_chunk(ref b, x.low);
    bytes::push_chunk(ref b, y.high);
    bytes::push_chunk(ref b, y.low);
    bytes::finish(b)
}

fn word(input: @Bytes, k: u32) -> u256 {
    bytes::load(input, (32 * k).into())
}

/// ecAdd(x1, y1, x2, y2): None for invalid points.
pub fn ec_add(input: @Bytes) -> Option<Bytes> {
    let p = point(word(input, 0), word(input, 1))?;
    let q = point(word(input, 2), word(input, 3))?;
    Some(encode(plus(p, q)))
}

/// ecMul(x, y, s): s * (x, y) for any 256-bit s; None for an invalid point.
pub fn ec_mul(input: @Bytes) -> Option<Bytes> {
    let p = point(word(input, 0), word(input, 1))?;
    let s = word(input, 2);
    let mut r = (0, 0);
    let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
    while bit != 0 {
        r = double(r);
        if s & bit != 0 {
            r = plus(r, p);
        }
        bit /= 2;
    }
    Some(encode(r))
}
