//! call / staticcall between hyperdrive contracts (HD0160, HD0161).
//!
//! The target alias is resolved through the registry and its `__evm_call`
//! (or `__evm_staticcall`) entry point runs with the same calldata. On the
//! EVM a failing callee returns 0 to the caller; the local runner gives the
//! same result. On Starknet today a failing callee reverts the whole
//! transaction, which is why inspecting the success flag is reported as
//! divergent (HD0161).
//!
//! A call with value moves value tokens (rt::value): to an address without
//! code by a plain transfer, to a contract by approving it and calling its
//! `__evm_call_value`, which pulls the amount. With too small a balance the
//! call fails without running the callee, as on the EVM. Value to an
//! address without code is paid only to a known account (the transaction's
//! account, a registered account, or a contract deployed at the alias's
//! number: rt::alias::can_pay); to any other address the call fails and
//! nothing moves, where the EVM would pay it (HD0112).

use starknet::SyscallResultTrait;
use starknet::syscalls::{call_contract_syscall, get_class_hash_at_syscall, library_call_syscall};
use super::env::{read_slot, write_slot};
use super::bytes;
use super::ctx::{self, Ctx};
use super::memory::{self, off32};

/// call(g, a, v, in, insize, out, outsize) -> success
#[inline(never)]
pub fn call(ref ctx: Ctx, g: u256, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    let _ = g;
    ctx::forget_caller(ref ctx);
    if v != 0 {
        // Value in a static frame is an exceptional halt of this frame.
        ctx::require_not_static(ref ctx);
        let me: felt252 = starknet::get_contract_address().into();
        if super::value::balance_of(me) < v {
            expand(ref ctx, i, isz, o, osz);
            ctx::set_returndata(ref ctx, bytes::empty());
            return 0;
        }
    }
    let is_static = ctx.f.is_static;
    invoke(ref ctx, a, v, i, isz, o, osz, is_static)
}

/// staticcall(g, a, in, insize, out, outsize) -> success
#[inline(never)]
pub fn staticcall(ref ctx: Ctx, g: u256, a: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    let _ = g;
    ctx::forget_caller(ref ctx);
    invoke(ref ctx, a, 0, i, isz, o, osz, true)
}

fn expand(ref ctx: Ctx, i: u256, isz: u256, o: u256, osz: u256) {
    if isz != 0 {
        memory::expand(ref ctx.mem, off32(i), off32(isz));
    }
    if osz != 0 {
        memory::expand(ref ctx.mem, off32(o), off32(osz));
    }
}

fn invoke(ref ctx: Ctx, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256, is_static: bool) -> u256 {
    expand(ref ctx, i, isz, o, osz);
    let input = ctx::read(ref ctx, i, isz);
    let target = a & 0xffffffffffffffffffffffffffffffffffffffff;
    if super::precompile::is_precompile(target) {
        if v != 0 {
            core::panics::panic(array!['hd: value to a precompile']);
        }
        match super::precompile::call(target, @input) {
            Some(out) => {
                store_returndata(ref ctx, out, o, osz);
                return 1;
            },
            None => {
                ctx::set_returndata(ref ctx, bytes::empty());
                return 0;
            },
        }
    }
    let (addr, is_contract, adapter) = super::alias::resolve_adapter(target);
    if adapter != 0 {
        // A native Cairo contract behind a link: run its adapter here
        // (library call), so the native contract sees this contract as caller.
        if v != 0 {
            core::panics::panic(array!['hd: value to a native link']);
        }
        let enc = bytes::to_felts(@input);
        let mut args = array![addr, enc.len().into()];
        args.append_span(enc.span());
        let (ok, data) = decode(library_call_syscall(adapter.try_into().unwrap(), selector!("__evm_adapt"), args.span()));
        store_returndata(ref ctx, data, o, osz);
        return if ok { 1 } else { 0 };
    }
    if !is_contract {
        // An address without code: the EVM call succeeds with no data.
        ctx::set_returndata(ref ctx, bytes::empty());
        if v != 0 {
            // Only to a known account: else the value would be lost
            // (rt::alias::can_pay). The call fails and nothing moves.
            if !super::alias::can_pay(addr, target) {
                return 0;
            }
            return if super::value::transfer(addr, v) { 1 } else { 0 };
        }
        return 0_u256 + 1;
    }
    let sel = if is_static {
        selector!("__evm_staticcall")
    } else if v != 0 {
        assert(super::value::approve(addr, v), 'hd: approve failed');
        selector!("__evm_call_value")
    } else {
        selector!("__evm_call")
    };
    // Serialized `calldata: Span<felt252>` argument: [n, len, chunks...].
    let enc = bytes::to_felts(@input);
    let mut args = array![enc.len().into()];
    args.append_span(enc.span());
    if v != 0 {
        args.append(v.low.into());
        args.append(v.high.into());
    }
    let (ok, data) = decode(call_contract_syscall(addr.try_into().unwrap(), sel, args.span()));
    if !ok && v != 0 {
        // The callee did not take the value: withdraw the approval.
        super::value::approve(addr, 0);
    }
    store_returndata(ref ctx, data, o, osz);
    if ok { 1 } else { 0 }
}

/// A callee's result: success and return data, or failure and its revert
/// data (`['hd_revert', len, chunks...]`; other panics carry none).
pub(crate) fn decode(r: starknet::SyscallResult<Span<felt252>>) -> (bool, bytes::Bytes) {
    match r {
        // Return value of type Span<felt252>: [n, len, chunks...].
        Ok(ret) => (true, bytes::from_felts(ret.slice(1, ret.len() - 1))),
        Err(panic) => {
            let p = panic.span();
            if p.len() > 1 && *p[0] == 'hd_revert' {
                (false, bytes::from_felts_prefix(p.slice(1, p.len() - 1)))
            } else {
                (false, bytes::empty())
            }
        },
    }
}

/// returndata := data; memory[o..o+min(osz, len)] := data
pub(crate) fn store_returndata(ref ctx: Ctx, data: bytes::Bytes, o: u256, osz: u256) {
    ctx::set_returndata(ref ctx, data);
    let n = if osz < ctx.f.returndata.len.into() { off32(osz) } else { ctx.f.returndata.len };
    if n > 0 {
        memory::copy_from_bytes(ref ctx.mem, off32(o), @ctx.f.returndata, 0, n);
    }
}

// ---- delegatecall (HD0162) ----------------------------------------------
//
// delegatecall runs the target's code on this contract's storage, keeping
// caller, value and the static flag: `library_call_syscall` with the
// target's class, entering `__evm_delegatecall`. That entry point is public,
// so a one-shot flag in the *executing* storage proves the entry came from
// a delegatecall of this contract: armed right before the library call and
// cleared right after (and by the entry itself). A direct external call
// runs on the target's own storage, where the flag is never armed, and is
// refused; so nobody can forge msg.value through it.

const NS_DELEGATE: felt252 = 'hd.delegate';

/// delegatecall(g, a, in, insize, out, outsize) -> success
#[inline(never)]
pub fn delegatecall(ref ctx: Ctx, g: u256, a: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    let _ = g;
    ctx::forget_caller(ref ctx);
    expand(ref ctx, i, isz, o, osz);
    let input = ctx::read(ref ctx, i, isz);
    let target = a & 0xffffffffffffffffffffffffffffffffffffffff;
    // A linked library (crate::libs): its class, embedded at build time,
    // runs by library call. No instance exists; the frame's code owner is
    // LIBRARY_OWNER + its alias, which is what its `library_deploy_address`
    // immutable reads (rt::env::loadimmutable).
    let lib = crate::libs::class_of(target);
    if lib != 0 {
        let target_felt: felt252 = target.try_into().unwrap();
        return run_delegate(ref ctx, lib.try_into().unwrap(), super::env::LIBRARY_OWNER + target_felt, @input, o, osz);
    }
    if super::precompile::is_precompile(target) {
        match super::precompile::call(target, @input) {
            Some(out) => {
                store_returndata(ref ctx, out, o, osz);
                return 1;
            },
            None => {
                ctx::set_returndata(ref ctx, bytes::empty());
                return 0;
            },
        }
    }
    let (addr, is_contract) = super::alias::resolve(target);
    if !is_contract {
        // No code: the EVM delegatecall succeeds with no data.
        ctx::set_returndata(ref ctx, bytes::empty());
        return 1;
    }
    let class = get_class_hash_at_syscall(addr.try_into().unwrap()).unwrap_syscall();
    run_delegate(ref ctx, class, addr, @input, o, osz)
}

/// Run `class`'s `__evm_delegatecall` on this storage with this frame's
/// value and static flag, `owner` as the code owner (whose immutables the
/// code reads); its return or revert data become returndata.
fn run_delegate(ref ctx: Ctx, class: starknet::ClassHash, owner: felt252, input: @bytes::Bytes, o: u256, osz: u256) -> u256 {
    write_slot(NS_DELEGATE, 0, 1);
    write_slot(NS_DELEGATE, 1, ctx.f.value);
    write_slot(NS_DELEGATE, 2, if ctx.f.is_static { 1 } else { 0 });
    write_slot(NS_DELEGATE, 3, owner.into());
    let enc = bytes::to_felts(input);
    let mut args = array![enc.len().into()];
    args.append_span(enc.span());
    let (ok, data) = decode(library_call_syscall(class, selector!("__evm_delegatecall"), args.span()));
    write_slot(NS_DELEGATE, 0, 0);
    store_returndata(ref ctx, data, o, osz);
    if ok { 1 } else { 0 }
}

/// Entry of `__evm_delegatecall`: (value, is_static, code owner) of the
/// delegating frame. Panics unless armed by `delegatecall` in this storage.
#[inline(never)]
pub fn delegate_entry() -> (u256, bool, felt252) {
    assert(read_slot(NS_DELEGATE, 0) == 1, 'hd: not a delegatecall');
    write_slot(NS_DELEGATE, 0, 0);
    let owner = read_slot(NS_DELEGATE, 3);
    (read_slot(NS_DELEGATE, 1), read_slot(NS_DELEGATE, 2) == 1, owner.try_into().unwrap())
}

// ---- EIP-1167 clones (HdClone, runtime/precompiles.cairo) ---------------

/// What an EIP-1167 minimal proxy's runtime code does, for the shared class
/// HdClone: DELEGATECALL its implementation (alias `target`, resolved in
/// address mode `mode`) with the whole calldata (`[len, chunks...]`), in
/// the current frame's storage with value `value` and static flag
/// `is_static`, then RETURN its return data (`[len, chunks...]`) or REVERT
/// with its revert data (a panic with the callee's panic data).
///
/// Spec (proofs/Hyperdrive/Clones.lean `runtime_forwards`): as
/// `delegatecall`: a precompile runs on the calldata (failure: revert with
/// no data); an address without code succeeds with no data; a contract's
/// class runs by library call of `__evm_delegatecall`, armed as
/// `run_delegate` does, with the contract itself as the code owner (its
/// immutables are the ones the code reads). The library call keeps the
/// caller, so the implementation sees the proxy's msg.sender, and
/// address(this) is the proxy's alias (this storage's).
#[inline(never)]
pub fn forward(target: u256, mode: u8, calldata: Span<felt252>, value: u256, is_static: bool) -> Span<felt252> {
    let t = target & 0xffffffffffffffffffffffffffffffffffffffff;
    if super::precompile::is_precompile(t) {
        return match super::precompile::call(t, @bytes::from_felts(calldata)) {
            Some(out) => bytes::to_felts(@out).span(),
            None => core::panics::panic(array!['hd_revert', 0]),
        };
    }
    let (addr, is_contract) = super::alias::resolve_mode(t, mode);
    if !is_contract {
        return bytes::to_felts(@bytes::empty()).span();
    }
    let class = get_class_hash_at_syscall(addr.try_into().unwrap()).unwrap_syscall();
    write_slot(NS_DELEGATE, 0, 1);
    write_slot(NS_DELEGATE, 1, value);
    write_slot(NS_DELEGATE, 2, if is_static { 1 } else { 0 });
    write_slot(NS_DELEGATE, 3, addr.into());
    let mut args = array![calldata.len().into()];
    args.append_span(calldata);
    let r = library_call_syscall(class, selector!("__evm_delegatecall"), args.span());
    write_slot(NS_DELEGATE, 0, 0);
    match r {
        // Return value of type Span<felt252>: [n, len, chunks...].
        Ok(ret) => ret.slice(1, ret.len() - 1),
        Err(panic) => core::panics::panic(panic),
    }
}
