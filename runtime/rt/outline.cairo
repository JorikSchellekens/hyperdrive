//! Outlined functions (hd-lower `outline`, SPEC "Outlining inside a
//! function"): a Yul function whose code does not fit in its class runs in
//! an outline class, reached by library call, on the same frame.
//!
//! The library call runs the outline class's code for this contract (same
//! storage, caller and address), and the frame travels with it: memory
//! (every byte below msize), calldata, returndata, the constructor
//! arguments (`code`), the static flag, call value, the last `datacopy`'d
//! child, the delegatecall code owner and the caller cache go in; memory,
//! returndata, the child and the caller cache, plus the function's results
//! or the successful halt that ended it, come back. A failing halt panics
//! in the outline class, and the library call's error re-panics here with
//! the same data, which is what the halt would have done in this class.
//!
//! Wire format of the call: `[id, n, args (high, low)..., frame...]`; of
//! the result: `[status, n, results (high, low)..., frame back...]` with
//! status 0 (returned), 1 (`return` with data: the bytes follow) or 2
//! (`stop`). Frames are encoded by `frame_out`/`frame_in` below.

use super::bytes::{self, Bytes};
use super::ctx::{self, Ctx, Halt};
use super::memory;

fn push_word(ref out: Array<felt252>, w: u256) {
    out.append(w.high.into());
    out.append(w.low.into());
}

fn take_word(ref d: Span<felt252>) -> u256 {
    let high: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    let low: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    u256 { high, low }
}

fn take_felt(ref d: Span<felt252>) -> felt252 {
    *d.pop_front().unwrap()
}

/// A `[len, chunks...]` byte string at the front of `d`.
fn take_bytes(ref d: Span<felt252>) -> Bytes {
    let b = bytes::from_felts_prefix(d);
    let n = (b.len + 15) / 16;
    d = d.slice(n + 1, d.len() - n - 1);
    b
}

fn push_bytes(ref out: Array<felt252>, b: @Bytes) {
    out.append_span(bytes::to_felts(b).span());
}

/// The bytes of memory below msize.
fn memory_bytes(ref c: Ctx) -> Bytes {
    let size = c.mem.size;
    if size == 0 {
        bytes::empty()
    } else {
        memory::read(ref c.mem, 0, size)
    }
}

/// Memory below `b.len` := b (msize becomes b.len, which is never below
/// the current msize: msize only grows, and the callee started from it).
fn set_memory(ref c: Ctx, b: @Bytes) {
    if b.len != 0 {
        memory::copy_from_bytes(ref c.mem, 0, b, 0, b.len);
    }
}

/// The caller's frame, sent to the outline class.
fn frame_out(ref c: Ctx, ref out: Array<felt252>) {
    let f = c.f.unbox();
    push_bytes(ref out, @f.calldata);
    push_bytes(ref out, @f.returndata);
    push_bytes(ref out, @f.code);
    out.append(if f.is_static { 1 } else { 0 });
    push_word(ref out, f.value);
    out.append(f.child);
    out.append(f.child_len.into());
    out.append(f.code_owner);
    push_word(ref out, f.caller);
    let m = memory_bytes(ref c);
    push_bytes(ref out, @m);
}

/// The frame `frame_out` sent, as a fresh context in the outline class.
fn frame_in(ref d: Span<felt252>) -> Ctx {
    let calldata = take_bytes(ref d);
    let returndata = take_bytes(ref d);
    let code = take_bytes(ref d);
    let is_static = take_felt(ref d) != 0;
    let value = take_word(ref d);
    let child = take_felt(ref d);
    let child_len: u32 = take_felt(ref d).try_into().unwrap();
    let code_owner = take_felt(ref d);
    let caller = take_word(ref d);
    let m = take_bytes(ref d);
    let mut c = ctx::new(calldata, code, is_static);
    ctx::set_returndata(ref c, returndata);
    ctx::set_value(ref c, value);
    ctx::set_child(ref c, child, child_len);
    ctx::set_code_owner(ref c, code_owner);
    ctx::set_caller(ref c, caller);
    set_memory(ref c, @m);
    c
}

/// What changed in the frame, sent back: returndata, the child, the caller
/// cache and memory.
fn frame_back(ref c: Ctx, ref out: Array<felt252>) {
    let f = c.f.unbox();
    push_bytes(ref out, @f.returndata);
    out.append(f.child);
    out.append(f.child_len.into());
    push_word(ref out, f.caller);
    let m = memory_bytes(ref c);
    push_bytes(ref out, @m);
}

fn frame_restore(ref c: Ctx, ref d: Span<felt252>) {
    let returndata = take_bytes(ref d);
    let child = take_felt(ref d);
    let child_len: u32 = take_felt(ref d).try_into().unwrap();
    let caller = take_word(ref d);
    let m = take_bytes(ref d);
    ctx::set_returndata(ref c, returndata);
    ctx::set_child(ref c, child, child_len);
    ctx::set_caller(ref c, caller);
    set_memory(ref c, @m);
}

/// Run outlined function `id` of outline class `class` with arguments
/// `args` on this frame: its results, or the successful halt (`return`,
/// `stop`) that ended the frame inside it. A failing halt inside it
/// panics with its data, so this panics with the same data.
/// Never inlined: one copy per class.
#[inline(never)]
pub fn call(ref c: Ctx, class: felt252, id: felt252, args: Span<u256>) -> Result<Span<u256>, Halt> {
    let mut data = array![id, args.len().into()];
    for a in args {
        push_word(ref data, *a);
    }
    frame_out(ref c, ref data);
    // The entry point takes one Span<felt252>: serialized as [n, felts...].
    let mut cd = array![data.len().into()];
    cd.append_span(data.span());
    let ret = match starknet::syscalls::library_call_syscall(class.try_into().unwrap(), selector!("__hd_outline"), cd.span()) {
        // The returned Span, serialized: [n, felts...].
        Ok(r) => r.slice(1, r.len() - 1),
        Err(p) => core::panics::panic(p),
    };
    let mut d = ret;
    let status = take_felt(ref d);
    let n: u32 = take_felt(ref d).try_into().unwrap();
    let mut results = array![];
    for _ in 0..n {
        results.append(take_word(ref d));
    }
    frame_restore(ref c, ref d);
    if status == 1 {
        return Err(Halt::Return(take_bytes(ref d)));
    }
    if status == 2 {
        return Err(Halt::Stop);
    }
    Ok(results.span())
}

/// Outline class side: decode the call (function id, arguments, frame).
pub fn enter(data: Span<felt252>) -> (felt252, Span<u256>, Ctx) {
    let mut d = data;
    let id = take_felt(ref d);
    let n: u32 = take_felt(ref d).try_into().unwrap();
    let mut args = array![];
    for _ in 0..n {
        args.append(take_word(ref d));
    }
    let c = frame_in(ref d);
    (id, args.span(), c)
}

/// Outline class side: encode how the function ended, and the frame.
pub fn leave(ref c: Ctx, r: Result<Span<u256>, Halt>) -> Span<felt252> {
    let mut out = array![];
    let halt = match r {
        Ok(results) => {
            out.append(0);
            out.append(results.len().into());
            for w in results {
                push_word(ref out, *w);
            }
            Option::None
        },
        Err(h) => match h {
            Halt::Return(b) => {
                out.append(1);
                out.append(0);
                Option::Some(b)
            },
            Halt::Stop => {
                out.append(2);
                out.append(0);
                Option::None
            },
            Halt::Revert(b) => core::panics::panic(super::entry::revert_data(@b)),
            Halt::Invalid => core::panics::panic(array!['hd_invalid']),
        },
    };
    frame_back(ref c, ref out);
    if let Option::Some(b) = halt {
        push_bytes(ref out, @b);
    }
    out.span()
}

/// The results of an outlined function that cannot end the frame
/// successfully (it has no `Result`): its run in the outline class can
/// only return or panic.
pub fn values(r: Result<Span<u256>, Halt>) -> Span<u256> {
    match r {
        Ok(v) => v,
        Err(_) => core::panic_with_felt252('hd: outlined halt'),
    }
}

/// The i-th result (the lowering's stubs destructure the results).
pub fn at(r: Span<u256>, i: u32) -> u256 {
    *r[i]
}
