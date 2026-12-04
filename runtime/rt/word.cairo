//! 256-bit word arithmetic with EVM semantics (all operations wrap mod 2^256).

use core::integer::u512_safe_div_rem_by_u256;
use core::num::traits::{WideMul, WrappingAdd, WrappingMul, WrappingSub};

pub const MAX: u256 = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
const MAX128: u128 = 0xffffffffffffffffffffffffffffffff;
const TOP: u128 = 0x80000000000000000000000000000000;

#[inline]
fn b(c: bool) -> u256 {
    if c { 1 } else { 0 }
}

/// 2^s for s < 128.
pub fn pow2_128(s: u32) -> u128 {
    let mut r: u128 = 1;
    if s & 1 != 0 { r *= 0x2; }
    if s & 2 != 0 { r *= 0x4; }
    if s & 4 != 0 { r *= 0x10; }
    if s & 8 != 0 { r *= 0x100; }
    if s & 16 != 0 { r *= 0x10000; }
    if s & 32 != 0 { r *= 0x100000000; }
    if s & 64 != 0 { r *= 0x10000000000000000; }
    r
}

/// 2^s as a u256, for s < 256.
fn pow2(s: u32) -> u256 {
    if s < 128 {
        u256 { low: pow2_128(s), high: 0 }
    } else {
        u256 { low: 0, high: pow2_128(s - 128) }
    }
}

/// add(x, y) = (x + y) mod 2^256
pub fn add(x: u256, y: u256) -> u256 { x.wrapping_add(y) }
/// sub(x, y) = (x - y) mod 2^256
pub fn sub(x: u256, y: u256) -> u256 { x.wrapping_sub(y) }
/// mul(x, y) = (x * y) mod 2^256
pub fn mul(x: u256, y: u256) -> u256 { x.wrapping_mul(y) }
/// div(x, y) = x / y, or 0 if y = 0
pub fn div(x: u256, y: u256) -> u256 { if y == 0 { 0 } else { x / y } }
/// mod(x, y) = x % y, or 0 if y = 0
pub fn mod_(x: u256, y: u256) -> u256 { if y == 0 { 0 } else { x % y } }

pub fn is_neg(x: u256) -> bool { x.high >= TOP }
pub fn neg(x: u256) -> u256 { sub(0, x) }
fn abs(x: u256) -> u256 { if is_neg(x) { neg(x) } else { x } }

/// sdiv(x, y): signed division truncating toward zero; 0 if y = 0;
/// sdiv(-2^255, -1) = -2^255.
pub fn sdiv(x: u256, y: u256) -> u256 {
    if y == 0 { return 0; }
    let q = abs(x) / abs(y);
    if is_neg(x) != is_neg(y) { neg(q) } else { q }
}

/// smod(x, y): signed remainder with the sign of x; 0 if y = 0.
pub fn smod(x: u256, y: u256) -> u256 {
    if y == 0 { return 0; }
    let r = abs(x) % abs(y);
    if is_neg(x) { neg(r) } else { r }
}

/// exp(x, y) = x^y mod 2^256
pub fn exp(x: u256, y: u256) -> u256 {
    let mut base = x;
    let mut e = y;
    let mut acc: u256 = 1;
    while e != 0 {
        if e.low & 1 == 1 { acc = mul(acc, base); }
        base = mul(base, base);
        e = e / 2;
    }
    acc
}

/// not(x) = bitwise complement
pub fn not(x: u256) -> u256 { u256 { low: MAX128 - x.low, high: MAX128 - x.high } }
pub fn lt(x: u256, y: u256) -> u256 { b(x < y) }
pub fn gt(x: u256, y: u256) -> u256 { b(x > y) }
/// slt: signed less-than, two's complement
pub fn slt(x: u256, y: u256) -> u256 {
    let (nx, ny) = (is_neg(x), is_neg(y));
    if nx != ny { b(nx) } else { b(x < y) }
}
pub fn sgt(x: u256, y: u256) -> u256 { slt(y, x) }
pub fn eq(x: u256, y: u256) -> u256 { b(x == y) }
pub fn iszero(x: u256) -> u256 { b(x == 0) }
pub fn and(x: u256, y: u256) -> u256 { x & y }
pub fn or(x: u256, y: u256) -> u256 { x | y }
pub fn xor(x: u256, y: u256) -> u256 { x ^ y }

/// byte(i, x): the i-th most significant byte of x, or 0 if i >= 32
pub fn byte(i: u256, x: u256) -> u256 {
    if i >= 32 { return 0; }
    let shift: u32 = (8 * (31 - i.low)).try_into().unwrap();
    shr(shift.into(), x) & 0xff
}

/// shl(s, x) = (x << s) mod 2^256, 0 if s >= 256
pub fn shl(s: u256, x: u256) -> u256 {
    if s >= 256 { return 0; }
    mul(x, pow2(s.low.try_into().unwrap()))
}

/// shr(s, x) = x >> s (logical), 0 if s >= 256
pub fn shr(s: u256, x: u256) -> u256 {
    if s >= 256 { return 0; }
    x / pow2(s.low.try_into().unwrap())
}

/// sar(s, x): arithmetic shift right
pub fn sar(s: u256, x: u256) -> u256 {
    if is_neg(x) {
        if s >= 256 { MAX } else { not(shr(s, not(x))) }
    } else {
        shr(s, x)
    }
}

/// addmod(x, y, n) = (x + y) % n computed without overflow; 0 if n = 0
pub fn addmod(x: u256, y: u256, n: u256) -> u256 {
    if n == 0 { return 0; }
    let a = x % n;
    let c = y % n;
    if a >= n - c { a - (n - c) } else { a + c }
}

/// mulmod(x, y, n) = (x * y) % n computed without overflow; 0 if n = 0
pub fn mulmod(x: u256, y: u256, n: u256) -> u256 {
    match n.try_into() {
        Some(nz) => {
            let (_, r) = u512_safe_div_rem_by_u256(x.wide_mul(y), nz);
            r
        },
        None => 0,
    }
}

/// signextend(i, x): sign-extend x from byte i (counting from the least significant)
pub fn signextend(i: u256, x: u256) -> u256 {
    if i >= 31 { return x; }
    let bit: u32 = (8 * i.low + 7).try_into().unwrap();
    let mask = sub(pow2(bit + 1), 1);
    if (x / pow2(bit)) & 1 == 1 { x | not(mask) } else { x & mask }
}

/// clz(x): number of leading zero bits (256 for x = 0)
pub fn clz(x: u256) -> u256 {
    let mut n: u256 = 0;
    let mut v = x;
    while n < 256 && !is_neg(v) {
        v = mul(v, 2);
        n += 1;
    }
    n
}
