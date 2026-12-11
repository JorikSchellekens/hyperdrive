//! Execution context of one call frame and the builtins that use it:
//! memory, calldata, returndata, code (constructor arguments), keccak,
//! and halting.

use core::keccak::cairo_keccak;
use core::hash::HashStateTrait;
use core::poseidon::PoseidonTrait;
use super::bytes::{self, Bytes};
use super::memory::{self, Memory, off32};
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, DivRemHelper, UnitInt, div_rem, upcast};
use super::word::pow2_128;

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
    /// caller()'s alias once this frame has looked it up, else NO_CALLER
    /// (see rt::env::caller).
    pub caller: u256,
}

/// `Frame::caller` before the first lookup: not a 160-bit alias.
pub const NO_CALLER: u256 = u256 { high: 0x100000000, low: 0 };

pub fn new(calldata: Bytes, code: Bytes, is_static: bool) -> Ctx {
    let f = Frame { calldata, returndata: bytes::empty(), code, is_static, value: 0, child: 0, child_len: 0, code_owner: 0, caller: NO_CALLER };
    Ctx { mem: memory::new(), f: BoxTrait::new(f) }
}

pub fn set_returndata(ref ctx: Ctx, data: Bytes) {
    let mut f = ctx.f.unbox();
    f.returndata = data;
    ctx.f = BoxTrait::new(f);
}

pub fn set_child(ref ctx: Ctx, child: felt252, child_len: u32) {
    let mut f = ctx.f.unbox();
    f.child = child;
    f.child_len = child_len;
    ctx.f = BoxTrait::new(f);
}

pub fn set_value(ref ctx: Ctx, value: u256) {
    let mut f = ctx.f.unbox();
    f.value = value;
    ctx.f = BoxTrait::new(f);
}

pub fn set_caller(ref ctx: Ctx, caller: u256) {
    let mut f = ctx.f.unbox();
    f.caller = caller;
    ctx.f = BoxTrait::new(f);
}

/// Before a call or create runs other code: that code may change what
/// the registry answers for this frame's caller, so look it up again.
pub fn forget_caller(ref ctx: Ctx) {
    if ctx.f.caller != NO_CALLER {
        set_caller(ref ctx, NO_CALLER);
    }
}

pub fn set_code_owner(ref ctx: Ctx, code_owner: felt252) {
    let mut f = ctx.f.unbox();
    f.code_owner = code_owner;
    ctx.f = BoxTrait::new(f);
}

/// Exceptional halt for a state change inside a static frame. Panicking
/// fails the whole frame; the caller's `staticcall` then returns 0 with
/// empty returndata, as on the EVM.
pub fn require_not_static(ref ctx: Ctx) {
    if ctx.f.is_static {
        core::panics::panic(array!['hd_static']);
    }
}

/// callvalue(): the value received by this call frame
pub fn callvalue(ref ctx: Ctx) -> u256 {
    ctx.f.value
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

/// mload(p) and mstore(p, v) as one shared function, for computed offsets
/// (the lowering picks these when p is not a literal; inlining `mload` and
/// `mstore` pays off only when p is a constant that folds).
#[inline(never)]
pub fn mload_at(ref ctx: Ctx, p: u256) -> u256 {
    mload(ref ctx, p)
}

#[inline(never)]
pub fn mstore_at(ref ctx: Ctx, p: u256, v: u256) {
    mstore(ref ctx, p, v)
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
    bytes::load(@ctx.f.calldata, p)
}

pub fn calldatasize(ref ctx: Ctx) -> u256 {
    ctx.f.calldata.len.into()
}

/// calldatacopy(t, f, s): memory[t..t+s] := calldata[f..f+s], zero-padded
pub fn calldatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.f.calldata.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.calldata, src_off, len)
}

pub fn returndatasize(ref ctx: Ctx) -> u256 {
    ctx.f.returndata.len.into()
}

/// returndatacopy(t, f, s): like calldatacopy, but reading past the end of
/// returndata is an exceptional halt (as `invalid()`).
/// Never inlined: one copy instead of one per constant argument (Cairo
/// specializes non-inlined callees on constants).
#[inline(never)]
pub fn returndatacopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let end = super::word::add(f, s);
    if end < f || end > ctx.f.returndata.len.into() {
        invalid();
    }
    let len = off32(s);
    if len == 0 { return; }
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.returndata, off32(f), len);
}

pub fn codesize(ref ctx: Ctx) -> u256 {
    ctx.f.code.len.into()
}

/// Never inlined: one copy instead of one per constant argument (Cairo
/// specializes non-inlined callees on constants).
#[inline(never)]
pub fn codecopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.f.code.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.code, src_off, len)
}

/// extcodecopy(a, t, f, s) (HD0142, divergent). Spec: writes s zero bytes
/// at memory[t..t+s] (expanding memory as the EVM does). For an address
/// that is not a hyperdrive contract this is the EVM's result: it has no
/// code (extcodesize gives 0, HD0140) and bytes past the end of code read
/// as zero. A hyperdrive contract has a Starknet class, not EVM bytecode:
/// its code reads as zeros too (where the EVM copies its bytecode).
/// An EIP-1167 proxy (HdClone) has EVM code: memory[t..t+s] := its code
/// from offset f, zero past the end, as on the EVM.
#[inline(never)]
pub fn extcodecopy(ref ctx: Ctx, a: u256, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    match super::env::clone_code(a) {
        Some(code) => {
            let src_off = clamp(f, code.len);
            memory::copy_from_bytes(ref ctx.mem, off32(t), @code, src_off, len)
        },
        None => memory::copy_from_bytes(ref ctx.mem, off32(t), @bytes::empty(), 0, len),
    }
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

/// keccak256(p, n) = keccak256(memory[p..p+n]) as a big-endian word.
///
/// Digests of this frame's earlier keccak256 calls are cached, keyed by
/// `keccak_key` of their input (in the memory dictionary, rt::memory's
/// cache section). keccak256 is a pure function, so a hit returns what the
/// syscall would; Solidity hashes the same mapping key several times in
/// one function (read, then write), and each Keccak syscall costs ~175k L2
/// gas of Starknet OS work.
pub fn keccak256(ref ctx: Ctx, p: u256, n: u256) -> u256 {
    let data = memory::read(ref ctx.mem, off32(p), off32(n));
    let key = keccak_key(@data);
    match memory::cache_get(ref ctx.mem, key) {
        Some(d) => d,
        None => {
            let d = keccak_bytes(@data);
            memory::cache_put(ref ctx.mem, key, d);
            d
        },
    }
}

/// Bit 255 (the top bit of the high half): hashed storage slots lie in
/// [2^255, 2^256).
const SLOT_TAG: u128 = 0x80000000000000000000000000000000;

/// slot_hash(p, n): the storage slot hyperdrive uses instead of
/// keccak256(memory[p..p+n]) where hd-lower's slot hashing pass
/// (crates/hd-lower/src/slots.rs) proved that hash is only a storage slot.
/// Spec: 2^255 + poseidon(n, c_1, .., c_k), the c_i the 16-byte big-endian
/// chunks of memory[p..p+n] with the tail chunk zero-padded (keccak_key's
/// hash: equal results mean equal bytes unless Poseidon collides,
/// A-SLOT-HASH). The Poseidon felt is below 2^252, so the slot lies in
/// [2^255, 2^255 + 2^252): it never equals a constant slot below 2^255
/// (solc's layout slots), and a slot plus an offset below 2^64 stays in the
/// range. A keccak-derived constant slot (ERC-1967, ERC-7201) at or above
/// 2^255 meets it only if Poseidon hits a range of 2^64 values fixed in
/// advance. `crate::slot_trace::record` is empty except in `diff`/`test`
/// builds, where it reports the preimage to the runner.
///
/// solc's mapping slots hash 64 bytes (key, slot) or 32 (array data) at
/// the scratch offset 0: for chunk-aligned 32 or 64 bytes the chunks are
/// read straight from memory and hashed with the unrolled Poseidon of
/// rt::env (the same value as keccak_key of memory::read's Bytes).
#[inline(never)]
pub fn slot_hash(ref ctx: Ctx, p: u256, n: u256) -> u256 {
    let off = off32(p);
    let len = off32(n);
    let h: u256 = if len == 64 && off % 16 == 0 {
        let (c0, c1, c2, c3) = memory::chunks4(ref ctx.mem, off);
        super::env::poseidon5(64, c0.into(), c1.into(), c2.into(), c3.into()).into()
    } else if len == 32 && off % 16 == 0 {
        let (c0, c1) = memory::chunks2(ref ctx.mem, off);
        super::env::poseidon3(32, c0.into(), c1.into()).into()
    } else {
        keccak_key(@memory::read(ref ctx.mem, off, len)).into()
    };
    let slot = u256 { high: h.high + SLOT_TAG, low: h.low };
    if crate::slot_trace::ON {
        crate::slot_trace::record(slot, @memory::read(ref ctx.mem, off, len));
    }
    slot
}

/// slot_hash(p, 64) where memory[p..p+64] holds the words a and b
/// (hd-lower memfwd, M6): its 16-byte chunks are a.high, a.low, b.high,
/// b.low, so this is 2^255 + poseidon(64, a.high, a.low, b.high, b.low),
/// slot_hash's value, computed without reading memory.
#[inline(never)]
pub fn slot_hash_words(a: u256, b: u256) -> u256 {
    let h: u256 = super::env::poseidon5(64, a.high.into(), a.low.into(), b.high.into(), b.low.into()).into();
    let slot = u256 { high: h.high + SLOT_TAG, low: h.low };
    if crate::slot_trace::ON {
        crate::slot_trace::record(slot, @Bytes { chunks: array![a.high, a.low, b.high, b.low].span(), len: 64 });
    }
    slot
}

/// slot_hash(p, 32) where memory[p..p+32] holds the word a:
/// 2^255 + poseidon(32, a.high, a.low).
#[inline(never)]
pub fn slot_hash_word(a: u256) -> u256 {
    let h: u256 = super::env::poseidon3(32, a.high.into(), a.low.into()).into();
    let slot = u256 { high: h.high + SLOT_TAG, low: h.low };
    if crate::slot_trace::ON {
        crate::slot_trace::record(slot, @Bytes { chunks: array![a.high, a.low].span(), len: 32 });
    }
    slot
}

/// Cache key of a keccak input: Poseidon over its length and chunks
/// (poseidon_hash_span([len, c_1, .., c_k]), absorbed one felt at a time).
/// `memory::read` masks the tail chunk, so equal (len, chunks) means equal
/// bytes; distinct inputs share a key only on a Poseidon collision
/// (assumption A-STORAGE-HASH).
fn keccak_key(b: @Bytes) -> felt252 {
    let mut st = PoseidonTrait::new().update(b.len.into());
    let mut cs = b.chunks;
    while let Some(c) = cs.pop_front() {
        st = st.update((*c).into());
    }
    st.finalize()
}

/// keccak256 of the bytes of `b`, as a big-endian word.
pub(crate) fn keccak_bytes(data: @Bytes) -> u256 {
    let (mut words, last, rem) = keccak_input(data);
    let h = cairo_keccak(ref words, last, rem);
    // cairo_keccak returns the digest as a little-endian u256.
    u256 {
        high: core::integer::u128_byte_reverse(h.low),
        low: core::integer::u128_byte_reverse(h.high),
    }
}

/// The keccak syscall's input for the bytes of `b`: full little-endian
/// u64 words, then the last `rem` (< 8) bytes as a little-endian number.
/// Byte-reversing a big-endian chunk makes it little-endian: its low 64
/// bits are the chunk's first 8 bytes, its high 64 bits the next 8.
fn keccak_input(b: @Bytes) -> (Array<u64>, u64, u32) {
    let mut words: Array<u64> = array![];
    let full = b.len / 16;
    let mut cs = b.chunks.slice(0, full);
    while let Some(c) = cs.pop_front() {
        let (hi, lo) = split64(core::integer::u128_byte_reverse(*c));
        words.append(lo);
        words.append(hi);
    }
    let n = b.len % 16;
    if n == 0 {
        return (words, 0, 0);
    }
    let r = core::integer::u128_byte_reverse(bytes::chunk(b, full));
    if n < 8 {
        let last: u64 = (r % pow2_128(8 * n)).try_into().unwrap();
        return (words, last, n);
    }
    let (hi, lo) = split64(r);
    words.append(lo);
    let last: u64 = (hi.into() % pow2_128(8 * (n - 8))).try_into().unwrap();
    (words, last, n - 8)
}

impl Split64Helper of DivRemHelper<u128, UnitInt<0x10000000000000000>> {
    type DivT = BoundedInt<0, 0xffffffffffffffff>;
    type RemT = BoundedInt<0, 0xffffffffffffffff>;
}

/// (x / 2^64, x % 2^64), as corelib's `Split` for u128 computes it (one
/// bounded division, no range checks on the halves).
fn split64(x: u128) -> (u64, u64) {
    let (hi, lo) = div_rem::<u128, _, Split64Helper>(x, 0x10000000000000000);
    (upcast(hi), upcast(lo))
}

// ---- halting ------------------------------------------------------------

/// return(p, s): end the call successfully with memory[p..p+s]
pub fn halt_return(ref ctx: Ctx, p: u256, s: u256) -> Halt {
    Halt::Return(read(ref ctx, p, s))
}

/// revert(p, s): end the call, undoing state changes, with memory[p..p+s].
/// A failing halt undoes the whole Starknet call, so it panics here with
/// the data `rt::entry::finish_call` would panic with for
/// `Err(Halt::Revert(memory[p..p+s]))` (see hd-lower `halts.rs`).
#[inline(never)]
pub fn revert(ref ctx: Ctx, p: u256, s: u256) -> core::never {
    core::panics::panic(super::entry::revert_data(@read(ref ctx, p, s)))
}

/// invalid(): exceptional halt; the panic `finish_call` makes of
/// `Err(Halt::Invalid)`.
#[inline(never)]
pub fn invalid() -> core::never {
    core::panics::panic(array!['hd_invalid'])
}

pub fn read(ref ctx: Ctx, p: u256, s: u256) -> Bytes {
    let len = off32(s);
    if len == 0 { return bytes::empty(); }
    memory::read(ref ctx.mem, off32(p), len)
}
