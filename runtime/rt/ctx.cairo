//! Execution context of one call frame and the builtins that use it:
//! memory, calldata, returndata, code (constructor arguments), keccak,
//! and halting.

use core::keccak::cairo_keccak;
use core::nullable::{FromNullableResult, match_nullable};
use core::dict::Felt252Dict;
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
    /// Digests of this frame's earlier keccak256 calls, keyed by
    /// `keccak_key` of their input. keccak256 is a pure function, so a hit
    /// returns what the syscall would; Solidity hashes the same mapping key
    /// several times in one function (read, then write), and each Keccak
    /// syscall costs ~175k L2 gas of Starknet OS work.
    kc: Felt252Dict<Nullable<u256>>,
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

pub fn new(calldata: Bytes, code: Bytes, is_static: bool) -> Ctx {
    let f = Frame { calldata, returndata: bytes::empty(), code, is_static, value: 0, child: 0, child_len: 0, code_owner: 0 };
    Ctx { mem: memory::new(), f: BoxTrait::new(f), kc: Default::default() }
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

pub fn codecopy(ref ctx: Ctx, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len == 0 { return; }
    let src_off = clamp(f, ctx.f.code.len);
    memory::copy_from_bytes(ref ctx.mem, off32(t), @ctx.f.code, src_off, len)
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
    let data = memory::read(ref ctx.mem, off32(p), off32(n));
    let key = keccak_key(@data);
    match match_nullable(ctx.kc.get(key)) {
        FromNullableResult::NotNull(d) => d.unbox(),
        FromNullableResult::Null => {
            let d = keccak_bytes(@data);
            ctx.kc.insert(key, NullableTrait::new(d));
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
pub fn slot_hash(ref ctx: Ctx, p: u256, n: u256) -> u256 {
    let data = memory::read(ref ctx.mem, off32(p), off32(n));
    let h: u256 = keccak_key(@data).into();
    let slot = u256 { high: h.high + SLOT_TAG, low: h.low };
    crate::slot_trace::record(slot, @data);
    slot
}

/// Cache key of a keccak input: Poseidon over its length and chunks.
/// `memory::read` masks the tail chunk, so equal (len, chunks) means equal
/// bytes; distinct inputs share a key only on a Poseidon collision
/// (assumption A-STORAGE-HASH).
fn keccak_key(b: @Bytes) -> felt252 {
    let mut s: Array<felt252> = array![b.len.into()];
    let mut cs = b.chunks;
    while let Some(c) = cs.pop_front() {
        s.append((*c).into());
    }
    core::poseidon::poseidon_hash_span(s.span())
}

/// keccak256 of the bytes of `b`, as a big-endian word.
fn keccak_bytes(data: @Bytes) -> u256 {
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
