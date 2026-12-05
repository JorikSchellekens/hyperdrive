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
    /// Everything else about the frame. Boxed so that `Ctx`, which every
    /// runtime call takes by `ref`, stays three felts: unboxed it was
    /// seventeen, and copying it in and out of each call dominated code
    /// size. Read with `ctx.f.field`; write with the setters below.
    pub f: Box<Frame>,
}

#[derive(Copy, Drop)]
pub struct Frame {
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

#[inline(never)]
pub fn new(calldata: Bytes, code: Bytes, is_static: bool) -> Ctx {
    let f = Frame { calldata, returndata: bytes::empty(), code, is_static, value: 0, child: 0, child_len: 0, code_owner: 0 };
    Ctx { mem: memory::new(), f: BoxTrait::new(f) }
}

#[inline(never)]
pub fn set_returndata(ref ctx: Ctx, data: Bytes) {
    let mut f = ctx.f.unbox();
    f.returndata = data;
    ctx.f = BoxTrait::new(f);
}

#[inline(never)]
pub fn set_child(ref ctx: Ctx, child: felt252, child_len: u32) {
    let mut f = ctx.f.unbox();
    f.child = child;
    f.child_len = child_len;
    ctx.f = BoxTrait::new(f);
}

#[inline(never)]
pub fn set_value(ref ctx: Ctx, value: u256) {
    let mut f = ctx.f.unbox();
    f.value = value;
    ctx.f = BoxTrait::new(f);
}

#[inline(never)]
pub fn set_code_owner(ref ctx: Ctx, code_owner: felt252) {
    let mut f = ctx.f.unbox();
    f.code_owner = code_owner;
    ctx.f = BoxTrait::new(f);
}

/// Exceptional halt for a state change inside a static frame. Panicking
/// fails the whole frame; the caller's `staticcall` then returns 0 with
/// empty returndata, as on the EVM.
#[inline(never)]
pub fn require_not_static(ref ctx: Ctx) {
    if ctx.f.is_static {
        core::panics::panic(array!['hd_static']);
    }
}

/// callvalue(): the value received by this call frame
#[inline(never)]
pub fn callvalue(ref ctx: Ctx) -> u256 {
    ctx.f.value
}

// ---- memory ----------------------------------------------------------

/// mload(p): memory[p..p+32] as a big-endian word
#[inline(never)]
pub fn mload(ref ctx: Ctx, p: u256) -> u256 {
    memory::load(ref ctx.mem, off32(p))
}

/// mstore(p, v): memory[p..p+32] := v
#[inline(never)]
pub fn mstore(ref ctx: Ctx, p: u256, v: u256) {
    memory::store(ref ctx.mem, off32(p), v)
}

/// mstore8(p, v): memory[p] := v & 0xff
#[inline(never)]
pub fn mstore8(ref ctx: Ctx, p: u256, v: u256) {
    memory::store_byte(ref ctx.mem, off32(p), (v.low & 0xff).try_into().unwrap())
}

/// msize(): size of active memory in bytes
#[inline(never)]
pub fn msize(ref ctx: Ctx) -> u256 {
    ctx.mem.size.into()
}

/// mcopy(t, f, s): memory[t..t+s] := memory[f..f+s]
#[inline(never)]
pub fn mcopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    memory::copy_within(ref ctx.mem, off32(t), off32(f), len)
}

/// memoryguard(x) = x (solc's annotation for memory-safe code)
#[inline(never)]
pub fn memoryguard(x: u256) -> u256 {
    x
}

// ---- calldata / returndata / code ------------------------------------

#[inline(never)]
pub fn calldataload(ref ctx: Ctx, p: u256) -> u256 {
    bytes::load(@ctx.f.calldata, p)
}

#[inline(never)]
pub fn calldatasize(ref ctx: Ctx) -> u256 {
    ctx.f.calldata.len.into()
}

/// calldatacopy(t, f, s): memory[t..t+s] := calldata[f..f+s], zero-padded
#[inline(never)]
pub fn calldatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.f.calldata.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.calldata, src_off, len)
}

#[inline(never)]
pub fn returndatasize(ref ctx: Ctx) -> u256 {
    ctx.f.returndata.len.into()
}

/// returndatacopy(t, f, s): like calldatacopy, but reading past the end of
/// returndata is an exceptional halt.
#[inline(never)]
pub fn returndatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) -> Result<(), Halt> {
    let end = super::word::add(f, s);
    if end < f || end > ctx.f.returndata.len.into() {
        return Err(Halt::Invalid);
    }
    let len = off32(s);
    if len == 0 { return Ok(()); }
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.returndata, off32(f), len);
    Ok(())
}

#[inline(never)]
pub fn codesize(ref ctx: Ctx) -> u256 {
    ctx.f.code.len.into()
}

#[inline(never)]
pub fn codecopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.f.code.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.code, src_off, len)
}

/// datasize / dataoffset of any object: 0 (see `Ctx::code`).
#[inline(never)]
pub fn datasize() -> u256 {
    0
}

#[inline(never)]
pub fn dataoffset() -> u256 {
    0
}

/// Offsets past the end read zeros; clamp to the end.
fn clamp(f: u256, len: u32) -> u32 {
    if f >= len.into() { len } else { f.try_into().unwrap() }
}

// ---- keccak -----------------------------------------------------------

/// keccak256(p, n) = keccak256(memory[p..p+n]) as a big-endian word
#[inline(never)]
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
#[inline(never)]
pub fn halt_return(ref ctx: Ctx, p: u256, s: u256) -> Halt {
    Halt::Return(read(ref ctx, p, s))
}

/// revert(p, s): end the call, undoing state changes, with memory[p..p+s]
#[inline(never)]
pub fn halt_revert(ref ctx: Ctx, p: u256, s: u256) -> Halt {
    Halt::Revert(read(ref ctx, p, s))
}

#[inline(never)]
pub fn read(ref ctx: Ctx, p: u256, s: u256) -> Bytes {
    let len = off32(s);
    if len == 0 { return bytes::empty(); }
    memory::read(ref ctx.mem, off32(p), len)
}
