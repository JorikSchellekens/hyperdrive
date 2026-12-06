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

/// POW2[s] = 2^s for s < 128. One lookup in this constant table replaces
/// computing 2^s from the bits of s (up to seven multiplications); shifts,
/// windows and byte accesses in memory, calldata and keccak all need one.
const POW2: [u128; 128] = [
    0x1, 0x2, 0x4, 0x8,
    0x10, 0x20, 0x40, 0x80,
    0x100, 0x200, 0x400, 0x800,
    0x1000, 0x2000, 0x4000, 0x8000,
    0x10000, 0x20000, 0x40000, 0x80000,
    0x100000, 0x200000, 0x400000, 0x800000,
    0x1000000, 0x2000000, 0x4000000, 0x8000000,
    0x10000000, 0x20000000, 0x40000000, 0x80000000,
    0x100000000, 0x200000000, 0x400000000, 0x800000000,
    0x1000000000, 0x2000000000, 0x4000000000, 0x8000000000,
    0x10000000000, 0x20000000000, 0x40000000000, 0x80000000000,
    0x100000000000, 0x200000000000, 0x400000000000, 0x800000000000,
    0x1000000000000, 0x2000000000000, 0x4000000000000, 0x8000000000000,
    0x10000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000,
    0x100000000000000, 0x200000000000000, 0x400000000000000, 0x800000000000000,
    0x1000000000000000, 0x2000000000000000, 0x4000000000000000, 0x8000000000000000,
    0x10000000000000000, 0x20000000000000000, 0x40000000000000000, 0x80000000000000000,
    0x100000000000000000, 0x200000000000000000, 0x400000000000000000, 0x800000000000000000,
    0x1000000000000000000, 0x2000000000000000000, 0x4000000000000000000, 0x8000000000000000000,
    0x10000000000000000000, 0x20000000000000000000, 0x40000000000000000000, 0x80000000000000000000,
    0x100000000000000000000, 0x200000000000000000000, 0x400000000000000000000, 0x800000000000000000000,
    0x1000000000000000000000, 0x2000000000000000000000, 0x4000000000000000000000, 0x8000000000000000000000,
    0x10000000000000000000000, 0x20000000000000000000000, 0x40000000000000000000000, 0x80000000000000000000000,
    0x100000000000000000000000, 0x200000000000000000000000, 0x400000000000000000000000, 0x800000000000000000000000,
    0x1000000000000000000000000, 0x2000000000000000000000000, 0x4000000000000000000000000, 0x8000000000000000000000000,
    0x10000000000000000000000000, 0x20000000000000000000000000, 0x40000000000000000000000000, 0x80000000000000000000000000,
    0x100000000000000000000000000, 0x200000000000000000000000000, 0x400000000000000000000000000, 0x800000000000000000000000000,
    0x1000000000000000000000000000, 0x2000000000000000000000000000, 0x4000000000000000000000000000, 0x8000000000000000000000000000,
    0x10000000000000000000000000000, 0x20000000000000000000000000000, 0x40000000000000000000000000000, 0x80000000000000000000000000000,
    0x100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000000000000000000, 0x800000000000000000000000000000,
    0x1000000000000000000000000000000, 0x2000000000000000000000000000000, 0x4000000000000000000000000000000, 0x8000000000000000000000000000000,
    0x10000000000000000000000000000000, 0x20000000000000000000000000000000, 0x40000000000000000000000000000000, 0x80000000000000000000000000000000,
];

/// 2^s for s < 128 (panics for s >= 128).
pub fn pow2_128(s: u32) -> u128 {
    *POW2.span()[s]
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
/// Never inlined: one copy per class instead of ~40 CASM felts at each of
/// solc's many call sites (SPEC "Passes before the lowering").
#[inline(never)]
pub fn add(x: u256, y: u256) -> u256 { x.wrapping_add(y) }
/// sub(x, y) = (x - y) mod 2^256
/// Never inlined, as `add`.
#[inline(never)]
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
#[inline(never)]
pub fn slt(x: u256, y: u256) -> u256 {
    let (nx, ny) = (is_neg(x), is_neg(y));
    if nx != ny { b(nx) } else { b(x < y) }
}
pub fn sgt(x: u256, y: u256) -> u256 { slt(y, x) }
pub fn eq(x: u256, y: u256) -> u256 { b(x == y) }
pub fn iszero(x: u256) -> u256 { b(is_zero(x)) }

/// x = 0, as a condition (the lowering's `if c`: c != 0 is `!is_zero(c)`).
/// Both halves are below 2^128, so their sum as felts is below 2^129 < P:
/// it is 0 exactly when both are. One felt test instead of two.
#[inline(always)]
pub fn is_zero(x: u256) -> bool {
    let s: felt252 = x.low.into() + x.high.into();
    s == 0
}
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
///
/// On the 128-bit halves: for 0 < s < 128, high = (x.high mod 2^(128-s)) * 2^s
/// + x.low / 2^(128-s) and low = (x.low mod 2^(128-s)) * 2^s; for s >= 128,
/// high = (x.low mod 2^(256-s)) * 2^(s-128) and low = 0.
/// Never inlined: one copy instead of one per constant argument (Cairo
/// specializes non-inlined callees on constants).
#[inline(never)]
pub fn shl(s: u256, x: u256) -> u256 {
    if s >= 256 { return 0; }
    let s: u32 = s.low.try_into().unwrap();
    if s == 0 { return x; }
    if s >= 128 {
        if s == 128 { return u256 { low: 0, high: x.low }; }
        return u256 { low: 0, high: (x.low % pow2_128(256 - s)) * pow2_128(s - 128) };
    }
    let p = pow2_128(s);
    let q = pow2_128(128 - s);
    u256 { low: (x.low % q) * p, high: (x.high % q) * p + x.low / q }
}

/// shr(s, x) = x >> s (logical), 0 if s >= 256
///
/// On the 128-bit halves: for 0 < s < 128, low = x.low / 2^s + (x.high mod
/// 2^s) * 2^(128-s) and high = x.high / 2^s; for s >= 128, low = x.high /
/// 2^(s-128) and high = 0.
/// Never inlined: one copy instead of one per constant argument (Cairo
/// specializes non-inlined callees on constants).
#[inline(never)]
pub fn shr(s: u256, x: u256) -> u256 {
    // solc's dispatcher selector, shr(224, calldataload(0)): the top 4 bytes.
    if s == 224 { return u256 { low: x.high / 0x1000000000000000000000000, high: 0 }; }
    if s >= 256 { return 0; }
    let s: u32 = s.low.try_into().unwrap();
    if s == 0 { return x; }
    if s >= 128 {
        return u256 { low: x.high / pow2_128(s - 128), high: 0 };
    }
    let p = pow2_128(s);
    let q = pow2_128(128 - s);
    u256 { low: x.low / p + (x.high % p) * q, high: x.high / p }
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
