//! Execution context of one call frame and the builtins that use it:
//! memory, calldata, returndata, code (constructor arguments), keccak,
//! and halting.

use core::keccak::cairo_keccak;
use super::bytes::{self, Bytes};
use super::memory::{self, Memory, off32};

/// How a call frame ends early: Yul `return`, `revert`, `stop`, `invalid`.
#[derive(Drop, Debug)]
pub enum Halt {
    Return: Bytes,
    Revert: Bytes,
    Stop,
    Invalid,
}

#[derive(Destruct)]
pub struct Ctx {
    pub mem: Memory,
    pub calldata: Bytes,
    pub returndata: Bytes,
    /// Constructor arguments. In the creation object, the virtual code is
    /// exactly these bytes: every `datasize`/`dataoffset` is 0, so solc's
    /// `codecopy(p, datasize(self), sub(codesize(), datasize(self)))`
    /// copies the arguments, and copying the runtime object copies nothing.
    pub code: Bytes,
    /// Entered through `staticcall` (directly or transitively): state
    /// changes are an exceptional halt of this frame.
    pub is_static: bool,
    /// callvalue(): value-token amount moved into this frame (rt::value).
    pub value: u256,
    /// Contract named by the last `datacopy` of a nested creation object
    /// (rt::create), or 0.
    pub child: felt252,
    /// Length of that child's EVM creation code, which precedes the
    /// constructor arguments in the init code `create` receives.
    pub child_len: u32,
    /// In a delegatecall frame: the Starknet address of the contract whose
    /// code runs, which owns the immutables (on the EVM they are part of
    /// that code). 0 otherwise.
    pub code_owner: felt252,
}

pub fn new(calldata: Bytes, code: Bytes, is_static: bool) -> Ctx {
    Ctx { mem: memory::new(), calldata, returndata: bytes::empty(), code, is_static, value: 0, child: 0, child_len: 0, code_owner: 0 }
}

/// Exceptional halt for a state change inside a static frame. Panicking
/// fails the whole frame; the caller's `staticcall` then returns 0 with
/// empty returndata, as on the EVM.
pub fn require_not_static(ref ctx: Ctx) {
    if ctx.is_static {
        core::panics::panic(array!['hd_static']);
    }
}

/// callvalue(): the value received by this call frame
pub fn callvalue(ref ctx: Ctx) -> u256 {
    ctx.value
}

// ---- memory ----------------------------------------------------------

/// mload(p): memory[p..p+32] as a big-endian word
pub fn mload(ref ctx: Ctx, p: u256) -> u256 {
    memory::load(ref ctx.mem, off32(p))
}

/// mstore(p, v): memory[p..p+32] := v
pub fn mstore(ref ctx: Ctx, p: u256, v: u256) {
    memory::store(ref ctx.mem, off32(p), v)
}

/// mstore8(p, v): memory[p] := v & 0xff
pub fn mstore8(ref ctx: Ctx, p: u256, v: u256) {
    memory::store_byte(ref ctx.mem, off32(p), (v.low & 0xff).try_into().unwrap())
}

/// msize(): size of active memory in bytes
pub fn msize(ref ctx: Ctx) -> u256 {
    ctx.mem.size.into()
}

/// mcopy(t, f, s): memory[t..t+s] := memory[f..f+s]
pub fn mcopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    memory::copy_within(ref ctx.mem, off32(t), off32(f), len)
}

/// memoryguard(x) = x (solc's annotation for memory-safe code)
pub fn memoryguard(x: u256) -> u256 {
    x
}

// ---- calldata / returndata / code ------------------------------------

pub fn calldataload(ref ctx: Ctx, p: u256) -> u256 {
    bytes::load(@ctx.calldata, p)
}

pub fn calldatasize(ref ctx: Ctx) -> u256 {
    ctx.calldata.len.into()
}

/// calldatacopy(t, f, s): memory[t..t+s] := calldata[f..f+s], zero-padded
pub fn calldatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.calldata.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.calldata, src_off, len)
}

pub fn returndatasize(ref ctx: Ctx) -> u256 {
    ctx.returndata.len.into()
}

/// returndatacopy(t, f, s): like calldatacopy, but reading past the end of
/// returndata is an exceptional halt.
pub fn returndatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) -> Result<(), Halt> {
    let end = super::word::add(f, s);
    if end < f || end > ctx.returndata.len.into() {
        return Err(Halt::Invalid);
    }
    let len = off32(s);
    if len == 0 { return Ok(()); }
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.returndata, off32(f), len);
    Ok(())
}

pub fn codesize(ref ctx: Ctx) -> u256 {
    ctx.code.len.into()
}

pub fn codecopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.code.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.code, src_off, len)
}

/// datasize / dataoffset of any object: 0 (see `Ctx::code`).
pub fn datasize() -> u256 {
    0
}

pub fn dataoffset() -> u256 {
    0
}

/// Offsets past the end read zeros; clamp to the end.
fn clamp(f: u256, len: u32) -> u32 {
    if f >= len.into() { len } else { f.try_into().unwrap() }
}

// ---- keccak -----------------------------------------------------------

/// keccak256(p, n) = keccak256(memory[p..p+n]) as a big-endian word
pub fn keccak256(ref ctx: Ctx, p: u256, n: u256) -> u256 {
    let off = off32(p);
    let len = off32(n);
    memory::expand(ref ctx.mem, off, len);
    let mut words: Array<u64> = array![];
    let mut i = 0;
    let full = len / 8;
    while i < full {
        words.append(le_word(ref ctx.mem, off + 8 * i, 8));
        i += 1;
    }
    let rem = len % 8;
    let last = if rem == 0 { 0 } else { le_word(ref ctx.mem, off + 8 * full, rem) };
    let h = cairo_keccak(ref words, last, rem);
    // cairo_keccak returns the digest as a little-endian u256.
    u256 {
        high: core::integer::u128_byte_reverse(h.low),
        low: core::integer::u128_byte_reverse(h.high),
    }
}

/// `n` bytes of memory at `off` as a little-endian u64.
fn le_word(ref m: Memory, off: u32, n: u32) -> u64 {
    let mut acc: u64 = 0;
    let mut j = n;
    while j > 0 {
        j -= 1;
        acc = acc * 0x100 + memory::load_byte(ref m, off + j).into();
    }
    acc
}

// ---- halting ------------------------------------------------------------

/// return(p, s): end the call successfully with memory[p..p+s]
pub fn halt_return(ref ctx: Ctx, p: u256, s: u256) -> Halt {
    Halt::Return(read(ref ctx, p, s))
}

/// revert(p, s): end the call, undoing state changes, with memory[p..p+s]
pub fn halt_revert(ref ctx: Ctx, p: u256, s: u256) -> Halt {
    Halt::Revert(read(ref ctx, p, s))
}

pub fn read(ref ctx: Ctx, p: u256, s: u256) -> Bytes {
    let len = off32(s);
    if len == 0 { return bytes::empty(); }
    memory::read(ref ctx.mem, off32(p), len)
}
