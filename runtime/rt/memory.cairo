//! EVM memory: a byte-addressed, zero-initialised array, stored as a
//! dictionary of big-endian 16-byte chunks. `size` tracks msize.
//!
//! Offsets at or beyond 2^32 cannot be reached on the EVM (memory expansion
//! would cost more gas than exists), so they halt as out-of-gas here too.

use core::dict::{Felt252Dict, Felt252DictTrait};
use super::bytes::{self, Bytes};
use super::word::pow2_128;

#[derive(Destruct)]
pub struct Memory {
    chunks: Felt252Dict<u128>,
    /// Active memory in bytes, always a multiple of 32 (msize).
    pub size: u32,
}

pub fn new() -> Memory {
    Memory { chunks: Default::default(), size: 0 }
}

/// Convert a u256 offset, treating unreachable offsets as out of gas.
pub fn off32(x: u256) -> u32 {
    let small: Option<u32> = x.try_into();
    match small {
        Some(v) => { assert(v < 0x80000000, 'hd: out of gas (memory)'); v },
        None => core::panic_with_felt252('hd: out of gas (memory)'),
    }
}

/// Expand active memory to cover [off, off + len) when len > 0.
pub fn expand(ref m: Memory, off: u32, len: u32) {
    if len == 0 { return; }
    let end = off + len;
    if end > m.size {
        m.size = (end + 31) / 32 * 32;
    }
}

#[inline]
fn get(ref m: Memory, k: u32) -> u128 {
    let key: felt252 = k.into();
    m.chunks.get(key)
}

#[inline]
fn set(ref m: Memory, k: u32, v: u128) {
    let key: felt252 = k.into();
    m.chunks.insert(key, v);
}

/// mload(off): 32 bytes at off, big-endian.
pub fn load(ref m: Memory, off: u32) -> u256 {
    expand(ref m, off, 32);
    let k = off / 16;
    let r = off % 16;
    if r == 0 {
        return u256 { high: get(ref m, k), low: get(ref m, k + 1) };
    }
    let c0 = get(ref m, k);
    let c1 = get(ref m, k + 1);
    let c2 = get(ref m, k + 2);
    bytes::window(c0, c1, c2, r)
}

/// mstore(off, v): write 32 bytes big-endian.
pub fn store(ref m: Memory, off: u32, v: u256) {
    expand(ref m, off, 32);
    let k = off / 16;
    let r = off % 16;
    if r == 0 {
        set(ref m, k, v.high);
        set(ref m, k + 1, v.low);
        return;
    }
    let s = pow2_128(8 * r); // 2^(8r)
    let t = pow2_128(8 * (16 - r)); // 2^(128 - 8r)
    let c0 = get(ref m, k);
    let c2 = get(ref m, k + 2);
    set(ref m, k, (c0 / t) * t + v.high / s);
    set(ref m, k + 1, (v.high % s) * t + v.low / s);
    set(ref m, k + 2, (v.low % s) * t + c2 % t);
}

pub fn load_byte(ref m: Memory, off: u32) -> u8 {
    let c = get(ref m, off / 16);
    let shift = pow2_128(8 * (15 - off % 16));
    ((c / shift) & 0xff).try_into().unwrap()
}

/// mstore8(off, v): write the low byte of v.
pub fn store_byte(ref m: Memory, off: u32, v: u8) {
    expand(ref m, off, 1);
    let k = off / 16;
    let shift = pow2_128(8 * (15 - off % 16));
    let c = get(ref m, k);
    let old = (c / shift) & 0xff;
    set(ref m, k, c - old * shift + v.into() * shift);
}

/// Copy `len` bytes of `src` starting at `src_off` into memory at `dst`
/// (zero-padded past the end of src). Used by calldatacopy, codecopy,
/// returndatacopy.
pub fn copy_from_bytes(ref m: Memory, dst: u32, src: @Bytes, src_off: u32, len: u32) {
    expand(ref m, dst, len);
    let mut i = 0;
    // Fast path: both sides chunk-aligned.
    if dst % 16 == 0 && src_off % 16 == 0 {
        while i + 16 <= len {
            set(ref m, (dst + i) / 16, bytes::chunk(src, (src_off + i) / 16));
            i += 16;
        }
    }
    while i < len {
        let b = if src_off + i < src.len { bytes::byte_at(src, src_off + i) } else { 0 };
        store_byte_raw(ref m, dst + i, b);
        i += 1;
    }
}

fn store_byte_raw(ref m: Memory, off: u32, v: u8) {
    let k = off / 16;
    let shift = pow2_128(8 * (15 - off % 16));
    let c = get(ref m, k);
    let old = (c / shift) & 0xff;
    set(ref m, k, c - old * shift + v.into() * shift);
}

/// mcopy(dst, src, len): memmove semantics.
pub fn copy_within(ref m: Memory, dst: u32, src: u32, len: u32) {
    if len == 0 { return; }
    expand(ref m, src, len);
    let data = read(ref m, src, len);
    copy_from_bytes(ref m, dst, @data, 0, len);
}

/// The bytes [off, off + len) as an immutable value.
pub fn read(ref m: Memory, off: u32, len: u32) -> Bytes {
    expand(ref m, off, len);
    let mut b = bytes::builder();
    let mut i = 0;
    if off % 16 == 0 {
        while i + 16 <= len {
            bytes::push_chunk(ref b, get(ref m, (off + i) / 16));
            i += 16;
        }
    }
    while i < len {
        bytes::push(ref b, load_byte(ref m, off + i));
        i += 1;
    }
    bytes::finish(b)
}
