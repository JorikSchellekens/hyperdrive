//! call / staticcall between hyperdrive contracts (HD0160, HD0161).
//!
//! The target alias is resolved through the registry and its `__evm_call`
//! (or `__evm_staticcall`) entry point runs with the same calldata. On the
//! EVM a failing callee returns 0 to the caller; the local runner gives the
//! same result. On Starknet today a failing callee reverts the whole
//! transaction, which is why inspecting the success flag is reported as
//! divergent (HD0161).

use starknet::syscalls::call_contract_syscall;
use super::bytes;
use super::ctx::{self, Ctx};
use super::memory::{self, off32};

/// call(g, a, v, in, insize, out, outsize) -> success
pub fn call(ref ctx: Ctx, g: u256, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    let _ = g;
    if v != 0 {
        // Transferring value: no address holds a balance (HD0111), so the
        // EVM fails the call before running the callee.
        expand(ref ctx, i, isz, o, osz);
        ctx.returndata = bytes::empty();
        return 0;
    }
    let is_static = ctx.is_static;
    invoke(ref ctx, a, i, isz, o, osz, is_static)
}

/// staticcall(g, a, in, insize, out, outsize) -> success
pub fn staticcall(ref ctx: Ctx, g: u256, a: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    let _ = g;
    invoke(ref ctx, a, i, isz, o, osz, true)
}

fn expand(ref ctx: Ctx, i: u256, isz: u256, o: u256, osz: u256) {
    if isz != 0 {
        memory::expand(ref ctx.mem, off32(i), off32(isz));
    }
    if osz != 0 {
        memory::expand(ref ctx.mem, off32(o), off32(osz));
    }
}

fn invoke(ref ctx: Ctx, a: u256, i: u256, isz: u256, o: u256, osz: u256, is_static: bool) -> u256 {
    expand(ref ctx, i, isz, o, osz);
    let input = ctx::read(ref ctx, i, isz);
    let target = a & 0xffffffffffffffffffffffffffffffffffffffff;
    if target != 0 && target <= 0x11 {
        core::panics::panic(array!['hd: precompile unsupported', target.low.into()]);
    }
    let (addr, is_contract) = super::alias::resolve(target);
    if !is_contract {
        // An address without code: the EVM call succeeds with no data.
        ctx.returndata = bytes::empty();
        return 0_u256 + 1;
    }
    let sel = if is_static { selector!("__evm_staticcall") } else { selector!("__evm_call") };
    // Serialized `calldata: Span<felt252>` argument: [n, len, chunks...].
    let enc = bytes::to_felts(@input);
    let mut args = array![enc.len().into()];
    args.append_span(enc.span());
    let (ok, data) = match call_contract_syscall(addr.try_into().unwrap(), sel, args.span()) {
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
    };
    ctx.returndata = data;
    let n = if osz < ctx.returndata.len.into() { off32(osz) } else { ctx.returndata.len };
    if n > 0 {
        memory::copy_from_bytes(ref ctx.mem, off32(o), @ctx.returndata, 0, n);
    }
    if ok { 1 } else { 0 }
}
