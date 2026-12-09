//! Differential check of the Lean runtime models (proofs/Hyperdrive/Word.lean,
//! Memory.lean, Keccak.lean, Storage.lean, Boundary.lean, Registry.lean,
//! Create.lean) against the Cairo runtime (runtime/rt, runtime/registry.cairo):
//! `hddiff runtime` prints inputs with the outputs the Lean models give;
//! `CHECK` runs them on the Cairo VM through the real runtime functions and
//! a deployed `HdRegistry`.
//!
//! Needs `lake` and `hyperdrive doctor`; without `lake` the test says so
//! and passes, unless `HD_REQUIRE_LEAN` is set. `HD_LEAN_DIFF_RT_N` sets
//! the cases per function (default 500), `HD_LEAN_DIFF_SEED` the seed,
//! `HD_LEAN_DIFF_SUITES` (e.g. "keccak storage") runs only those suites.

use std::path::PathBuf;
use std::process::Command;

use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use hd_cairo::{Project, compile, toolchain};
use starknet_types_core::felt::Felt;

fn hddiff() -> Option<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    match Command::new("lake").args(["build", "hddiff"]).current_dir(&dir).output() {
        Ok(o) if o.status.success() => Some(dir.join(".lake/build/bin/hddiff")),
        Ok(o) => panic!("lake build hddiff failed:\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)),
        Err(_) if std::env::var_os("HD_REQUIRE_LEAN").is_none() => {
            eprintln!("lean_diff: `lake` not found, Lean differential check skipped");
            None
        }
        Err(e) => panic!("running lake: {e}"),
    }
}

/// Runs the records `hddiff runtime` prints (proofs/Diff.lean: tag 0 a word
/// function case, 1 a memory store/load sequence, 2 memory writes and
/// keccak256, 3 storage writes and reads, 4 a call boundary decoding, 5
/// alias registry operations and queries, 6 create addresses, nonces and
/// deferred constructors, 7 a word builtin of OutlineEnvProof.pureFns, 8 a
/// frame through call's decode / store_returndata, create::prepare,
/// env::log and ctx::slot_hash) through the runtime; returns the ids of the cases
/// whose result differs from the Lean model's. The harness runs as a
/// contract at `H`, the registry admin; it deploys a fresh `HdRegistry` (and
/// `Probe`, for rt::alias's deferred constructor) where a case needs one.
/// To check another model, add a record kind here and a suite in Diff.lean.
const CHECK: &str = r#"use super::rt;
use super::registry::HdRegistry;
use core::poseidon::poseidon_hash_span;
use starknet::ContractAddress;
use starknet::storage_access::{
    storage_address_from_base, storage_address_from_base_and_offset, storage_base_address_from_felt252,
};
use starknet::syscalls::{call_contract_syscall, deploy_syscall, storage_read_syscall};
use starknet::testing::{pop_log_raw, set_account_contract_address, set_contract_address};

/// The harness's own address, admin of the registries it deploys.
const H: felt252 = 0x4844;
const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

/// rt::alias::defer and take_deferred, behind an entry point so a failed
/// take is an error the harness sees.
#[starknet::contract]
pub mod Probe {
    use super::super::rt;
    #[storage]
    struct Storage {}

    #[external(v0)]
    fn defer(ref self: ContractState, d: felt252) {
        rt::alias::defer(0x99, d)
    }

    #[external(v0)]
    fn take(ref self: ContractState, caller: felt252) -> felt252 {
        rt::alias::take_deferred(caller)
    }
}

fn num(ref d: Span<felt252>) -> u32 {
    (*d.pop_front().unwrap()).try_into().unwrap()
}

fn felt(ref d: Span<felt252>) -> felt252 {
    *d.pop_front().unwrap()
}

fn word(ref d: Span<felt252>) -> u256 {
    let low: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    let high: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    u256 { low, high }
}

fn addr(x: felt252) -> ContractAddress {
    x.try_into().unwrap()
}

fn as_word(r: Span<felt252>, i: u32) -> u256 {
    u256 { low: (*r[i]).try_into().unwrap(), high: (*r[i + 1]).try_into().unwrap() }
}

/// call_contract from `me`; None if the call failed.
fn call_from(me: felt252, to: felt252, sel: felt252, args: Array<felt252>) -> Option<Span<felt252>> {
    set_contract_address(addr(me));
    let r = call_contract_syscall(addr(to), sel, args.span());
    set_contract_address(addr(H));
    match r {
        Result::Ok(v) => Option::Some(v),
        Result::Err(_) => Option::None,
    }
}

fn deploy(class: starknet::ClassHash, salt: felt252) -> felt252 {
    set_contract_address(addr(H));
    set_account_contract_address(addr(H));
    let (a, _) = deploy_syscall(class, salt, array![].span(), false).unwrap();
    a.into()
}

fn op(o: u32, x: u256, y: u256, z: u256) -> u256 {
    if o == 0 { rt::word::sdiv(x, y) }
    else if o == 1 { rt::word::smod(x, y) }
    else if o == 2 { rt::word::slt(x, y) }
    else if o == 3 { rt::word::shl(x, y) }
    else if o == 4 { rt::word::shr(x, y) }
    else if o == 5 { rt::word::sar(x, y) }
    else if o == 6 { rt::word::byte(x, y) }
    else if o == 7 { rt::word::addmod(x, y, z) }
    else if o == 8 { rt::word::exp(x, y) }
    else if o == 9 { rt::word::signextend(x, y) }
    else if o == 10 { rt::word::not(x) }
    else if o == 11 { rt::word::iszero(x) }
    else if o == 12 { rt::word::sub(x, y) }
    else { core::panic_with_felt252('lean_diff: bad op') }
}

fn word_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    let o = num(ref d);
    let x = word(ref d);
    let y = word(ref d);
    let z = word(ref d);
    let e = word(ref d);
    let id = felt(ref d);
    if op(o, x, y, z) != e {
        bad.append(id);
    }
}

fn memory_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    let mut m = rt::memory::new();
    let k = num(ref d);
    for _ in 0..k {
        let kind = num(ref d);
        let off = num(ref d);
        let v = word(ref d);
        if kind == 0 {
            rt::memory::store(ref m, off, v);
        } else {
            rt::memory::store_byte(ref m, off, v.low.try_into().unwrap());
        }
    };
    let l = num(ref d);
    for _ in 0..l {
        let off = num(ref d);
        let e = word(ref d);
        let id = felt(ref d);
        if rt::memory::load(ref m, off) != e {
            bad.append(id);
        }
    };
}

/// mstore / mstore8 into a fresh frame, then keccak256(off, len) (through
/// the frame's cache when the range repeats).
fn keccak_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    let mut ctx = rt::ctx::new(rt::bytes::empty(), rt::bytes::empty(), false);
    let k = num(ref d);
    for _ in 0..k {
        let kind = num(ref d);
        let off = num(ref d);
        if kind == 0 {
            let v = word(ref d);
            rt::ctx::mstore(ref ctx, off.into(), v);
        } else if kind == 1 {
            let b = num(ref d);
            rt::ctx::mstore8(ref ctx, off.into(), b.into());
        } else {
            let len = num(ref d);
            let e = word(ref d);
            let id = felt(ref d);
            if rt::ctx::keccak256(ref ctx, off.into(), len.into()) != e {
                bad.append(id);
            }
        }
    };
}

/// sstore / write_slot and sload / read_slot on a fresh contract; reads
/// also compare the raw felts at offsets 0 and 1 of the slot's base
/// (recomputed with corelib's poseidon_hash_span).
fn storage_case(ref d: Span<felt252>, ref bad: Array<felt252>, me: felt252) {
    set_contract_address(addr(me));
    let mut ctx = rt::ctx::new(rt::bytes::empty(), rt::bytes::empty(), false);
    let k = num(ref d);
    for _ in 0..k {
        let kind = num(ref d);
        let ns = felt(ref d);
        let s = word(ref d);
        if kind == 0 {
            let v = word(ref d);
            if ns == 0 {
                rt::env::sstore(ref ctx, s, v);
            } else {
                rt::env::write_slot(ns, s, v);
            }
        } else {
            let e = word(ref d);
            let r0 = felt(ref d);
            let r1 = felt(ref d);
            let id = felt(ref d);
            let got = if ns == 0 { rt::env::sload(s) } else { rt::env::read_slot(ns, s) };
            let h = if ns == 0 {
                poseidon_hash_span(array![s.high.into(), s.low.into()].span())
            } else {
                poseidon_hash_span(array![ns, s.high.into(), s.low.into()].span())
            };
            let base = storage_base_address_from_felt252(h);
            let x0 = storage_read_syscall(0, storage_address_from_base(base)).unwrap();
            let x1 = storage_read_syscall(0, storage_address_from_base_and_offset(base, 1)).unwrap();
            if got != e || x0 != r0 || x1 != r1 {
                bad.append(id);
            }
        }
    };
    set_contract_address(addr(H));
}

/// from_felts_prefix, then every byte_at (past the length too), the
/// chunks and the length.
fn boundary_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    let nd = num(ref d);
    let mut v: Array<felt252> = array![];
    for _ in 0..nd {
        v.append(felt(ref d));
    };
    let b = rt::bytes::from_felts_prefix(v.span());
    let mut ok = true;
    let l = num(ref d);
    for i in 0..l {
        let e = felt(ref d);
        let x: felt252 = rt::bytes::byte_at(@b, i).into();
        if x != e {
            ok = false;
        }
    };
    let nc = num(ref d);
    if nc != b.chunks.len() {
        ok = false;
    }
    for i in 0..nc {
        let e = felt(ref d);
        let x: felt252 = rt::bytes::chunk(@b, i).into();
        if x != e {
            ok = false;
        }
    };
    let len = felt(ref d);
    let id = felt(ref d);
    if !ok || len != b.len.into() {
        bad.append(id);
    }
}

/// Registry operations and queries on a fresh HdRegistry, which is also
/// this harness's registry for rt::alias (address mode 1).
fn registry_case(ref d: Span<felt252>, ref bad: Array<felt252>, salt: felt252) {
    let reg = deploy(HdRegistry::TEST_CLASS_HASH, salt);
    rt::env::write_slot('hd.alias', 0, reg.into());
    let k = num(ref d);
    for _ in 0..k {
        let kind = num(ref d);
        if kind == 0 {
            let me = felt(ref d);
            let al = word(ref d);
            let dep = felt(ref d);
            let code = felt(ref d);
            let id = felt(ref d);
            let got = match call_from(H, reg, selector!("pin"), array![dep, al.low.into(), al.high.into()]) {
                Option::None => 0,
                Option::Some(_) => match call_from(me, reg, selector!("register_with"), array![dep, 0]) {
                    Option::None => 1,
                    Option::Some(r) => if as_word(r, 0) == al { 2 } else { 3 },
                },
            };
            if got != code {
                bad.append(id);
            }
        } else if kind == 1 {
            let al = word(ref d);
            let t = felt(ref d);
            let code = felt(ref d);
            let id = felt(ref d);
            let got = match call_from(H, reg, selector!("link"), array![al.low.into(), al.high.into(), t]) {
                Option::None => 0,
                Option::Some(_) => 1,
            };
            if got != code {
                bad.append(id);
            }
        } else if kind == 2 {
            let x = felt(ref d);
            let e = word(ref d);
            let e_at = word(ref d);
            let id = felt(ref d);
            let r = call_from(H, reg, selector!("alias_of"), array![x]).unwrap();
            if as_word(r, 0) != e || rt::alias::alias_of_at(x, 1) != e_at {
                bad.append(id);
            }
        } else if kind == 4 {
            let x = felt(ref d);
            let code = felt(ref d);
            let id = felt(ref d);
            let got = match call_from(x, reg, selector!("register_account"), array![]) {
                Option::None => 0,
                Option::Some(_) => 1,
            };
            if got != code {
                bad.append(id);
            }
        } else {
            let q = word(ref d);
            let by_alias = felt(ref d);
            let contract = felt(ref d);
            let mut ok = true;
            let a = q & LOW160;
            let r = call_from(H, reg, selector!("resolve"), array![a.low.into(), a.high.into()]).unwrap();
            let c: felt252 = if *r[1] != 0 { 1 } else { 0 };
            if *r[0] != by_alias || c != contract {
                ok = false;
            }
            for m in 0..4_u8 {
                let e = felt(ref d);
                let r = call_from(H, reg, selector!("resolve_with"), array![a.low.into(), a.high.into(), m.into()])
                    .unwrap();
                let got = if *r[0] != 0 { *r[0] } else { a.try_into().unwrap() };
                if got != e {
                    ok = false;
                }
            };
            // rt::alias::resolve as the transaction's account `tx` sees it (resolveTx).
            let tx = felt(ref d);
            let e_rt = felt(ref d);
            set_account_contract_address(addr(tx));
            let (got, _) = rt::alias::resolve(q);
            set_account_contract_address(addr(H));
            let id = felt(ref d);
            if !ok || got != e_rt {
                bad.append(id);
            }
        }
    };
}

fn create_case(ref d: Span<felt252>, ref bad: Array<felt252>, salt: felt252) {
    let kind = num(ref d);
    if kind == 0 {
        let sender = word(ref d);
        let nonce: u64 = felt(ref d).try_into().unwrap();
        let e = word(ref d);
        let id = felt(ref d);
        if HdRegistry::create_address(sender, nonce) != e {
            bad.append(id);
        }
    } else if kind == 1 {
        let sender = word(ref d);
        let s = word(ref d);
        let ih = word(ref d);
        let e = word(ref d);
        let id = felt(ref d);
        if HdRegistry::create2_address(sender, s, ih) != e {
            bad.append(id);
        }
    } else if kind == 2 {
        let reg = deploy(HdRegistry::TEST_CLASS_HASH, salt);
        let dep = felt(ref d);
        let is_contract = felt(ref d);
        let al = word(ref d);
        let d0 = felt(ref d);
        let k = num(ref d);
        let mut ok = true;
        if is_contract == 1 {
            call_from(H, reg, selector!("pin"), array![d0, al.low.into(), al.high.into()]).unwrap();
            let r = call_from(dep, reg, selector!("register_with"), array![d0, 0]).unwrap();
            if as_word(r, 0) != al {
                ok = false;
            }
        }
        for _ in 0..k {
            let failed = felt(ref d);
            let child = felt(ref d);
            let e = word(ref d);
            let id = felt(ref d);
            if failed == 0 {
                let r = call_from(child, reg, selector!("register_with"), array![dep, 0]).unwrap();
                if !ok || as_word(r, 0) != e {
                    bad.append(id);
                }
            } else {
                call_from(dep, reg, selector!("create_failed"), array![]).unwrap();
                if !ok || e != 0 {
                    bad.append(id);
                }
            }
        };
    } else {
        let p = deploy(Probe::TEST_CLASS_HASH, salt);
        let dd = felt(ref d);
        call_from(H, p, selector!("defer"), array![dd]).unwrap();
        let k = num(ref d);
        for _ in 0..k {
            let caller = felt(ref d);
            let e = felt(ref d);
            let id = felt(ref d);
            let got = match call_from(H, p, selector!("take"), array![caller]) {
                Option::None => 0,
                Option::Some(_) => 1,
            };
            if got != e {
                bad.append(id);
            }
        };
    }
}

/// The word builtins in the order of OutlineEnvProof.pureFns (26 is `pop`).
fn pure_op(o: u32, x: u256, y: u256, z: u256) -> u256 {
    if o == 0 { rt::word::add(x, y) }
    else if o == 1 { rt::word::sub(x, y) }
    else if o == 2 { rt::word::mul(x, y) }
    else if o == 3 { rt::word::div(x, y) }
    else if o == 4 { rt::word::mod_(x, y) }
    else if o == 5 { rt::word::sdiv(x, y) }
    else if o == 6 { rt::word::smod(x, y) }
    else if o == 7 { rt::word::exp(x, y) }
    else if o == 8 { rt::word::lt(x, y) }
    else if o == 9 { rt::word::gt(x, y) }
    else if o == 10 { rt::word::slt(x, y) }
    else if o == 11 { rt::word::sgt(x, y) }
    else if o == 12 { rt::word::eq(x, y) }
    else if o == 13 { rt::word::and(x, y) }
    else if o == 14 { rt::word::or(x, y) }
    else if o == 15 { rt::word::xor(x, y) }
    else if o == 16 { rt::word::byte(x, y) }
    else if o == 17 { rt::word::shl(x, y) }
    else if o == 18 { rt::word::shr(x, y) }
    else if o == 19 { rt::word::sar(x, y) }
    else if o == 20 { rt::word::signextend(x, y) }
    else if o == 21 { rt::word::not(x) }
    else if o == 22 { rt::word::iszero(x) }
    else if o == 23 { rt::word::clz(x) }
    else if o == 24 { rt::word::addmod(x, y, z) }
    else if o == 25 { rt::word::mulmod(x, y, z) }
    else { core::panic_with_felt252('lean_diff: bad pure op') }
}

fn pure_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    let o = num(ref d);
    let x = word(ref d);
    let y = word(ref d);
    let z = word(ref d);
    let k = num(ref d);
    let mut e: Array<u256> = array![];
    for _ in 0..k {
        e.append(word(ref d));
    };
    let id = felt(ref d);
    let ok = if o == 26 { k == 0 } else { k == 1 && pure_op(o, x, y, z) == *e[0] };
    if !ok {
        bad.append(id);
    }
}

fn felts(ref d: Span<felt252>) -> Array<felt252> {
    let m = num(ref d);
    let mut a: Array<felt252> = array![];
    for _ in 0..m {
        a.append(felt(ref d));
    };
    a
}

/// One frame through call's decode + store_returndata, create::prepare,
/// env::log, ctx::slot_hash, mstore and mload; compares results, the
/// emitted events, msize, returndata and the child against the model.
fn frame_case(ref d: Span<felt252>, ref bad: Array<felt252>) {
    set_contract_address(addr(H));
    while let Option::Some(_) = pop_log_raw(addr(H)) {};
    let mut ctx = rt::ctx::new(rt::bytes::empty(), rt::bytes::empty(), false);
    let k = num(ref d);
    for _ in 0..k {
        let kind = num(ref d);
        if kind == 0 {
            let off = felt(ref d);
            let v = word(ref d);
            rt::ctx::mstore(ref ctx, off.into(), v);
        } else if kind == 1 {
            let err = num(ref d);
            let r = felts(ref d);
            let o = felt(ref d);
            let osz = word(ref d);
            let e = num(ref d);
            let id = felt(ref d);
            let res: starknet::SyscallResult<Span<felt252>> = if err == 0 { Result::Ok(r.span()) } else { Result::Err(r) };
            let (ok, data) = rt::call::decode(res);
            rt::call::store_returndata(ref ctx, data, o.into(), osz);
            if (if ok { 1 } else { 0 }) != e {
                bad.append(id);
            }
        } else if kind == 2 {
            let name = felt(ref d);
            let c = felts(ref d);
            let t = felt(ref d);
            let f = word(ref d);
            let s = felt(ref d);
            rt::create::prepare(ref ctx, name, rt::bytes::from_felts(c.span()), t.into(), f, s.into());
        } else if kind == 3 {
            let p = felt(ref d);
            let s = felt(ref d);
            let nt = num(ref d);
            let mut ts: Array<u256> = array![];
            for _ in 0..nt {
                ts.append(word(ref d));
            };
            let e = felts(ref d);
            let id = felt(ref d);
            rt::env::log(ref ctx, p.into(), s.into(), ts.span());
            let same = match pop_log_raw(addr(H)) {
                Option::Some((keys, data)) => {
                    let mut got: Array<felt252> = array![];
                    got.append_span(keys);
                    got.append_span(data);
                    got.span() == e.span()
                },
                Option::None => false,
            };
            if !same {
                bad.append(id);
            }
        } else if kind == 4 {
            let p = felt(ref d);
            let n = felt(ref d);
            let a = felts(ref d);
            let tr = felts(ref d);
            let id = felt(ref d);
            let slot = rt::ctx::slot_hash(ref ctx, p.into(), n.into());
            let h: u256 = poseidon_hash_span(a.span()).into();
            let mut same = slot == u256 { high: h.high + 0x80000000000000000000000000000000, low: h.low };
            match pop_log_raw(addr(H)) {
                Option::Some((keys, data)) => {
                    let mut want: Array<felt252> = array![slot.high.into(), slot.low.into()];
                    want.append_span(tr.span());
                    if keys != array!['hd.slot_trace'].span() || data != want.span() {
                        same = false;
                    }
                },
                Option::None => { same = false; },
            }
            if !same {
                bad.append(id);
            }
        } else if kind == 5 {
            let size = felt(ref d);
            let rd = felts(ref d);
            let child = felt(ref d);
            let cl = num(ref d);
            let id = felt(ref d);
            let got = rt::bytes::to_felts(@ctx.f.returndata);
            if rt::ctx::msize(ref ctx) != size.into() || got.span() != rd.span() || ctx.f.child != child
                || ctx.f.child_len != cl {
                bad.append(id);
            }
        } else {
            let off = felt(ref d);
            let v = word(ref d);
            let id = felt(ref d);
            if rt::ctx::mload(ref ctx, off.into()) != v {
                bad.append(id);
            }
        }
    };
}

#[inline(never)]
pub fn check(mut d: Span<felt252>) -> Array<felt252> {
    set_contract_address(addr(H));
    let mut bad: Array<felt252> = array![];
    let mut fresh: felt252 = 0x10000;
    while let Option::Some(tag) = d.pop_front() {
        let tag = *tag;
        fresh += 1;
        if tag == 0 {
            word_case(ref d, ref bad);
        } else if tag == 1 {
            memory_case(ref d, ref bad);
        } else if tag == 2 {
            keccak_case(ref d, ref bad);
        } else if tag == 3 {
            storage_case(ref d, ref bad, fresh);
        } else if tag == 4 {
            boundary_case(ref d, ref bad);
        } else if tag == 5 {
            registry_case(ref d, ref bad, fresh);
        } else if tag == 6 {
            create_case(ref d, ref bad, fresh);
        } else if tag == 7 {
            pure_case(ref d, ref bad);
        } else if tag == 8 {
            frame_case(ref d, ref bad);
        } else {
            core::panic_with_felt252('lean_diff: bad tag');
        }
    };
    bad
}

#[test]
fn keep() {
    let _ = check(array![].span());
}
"#;

#[test]
fn runtime_matches_lean() {
    let Some(exe) = hddiff() else { return };
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let n: u64 = std::env::var("HD_LEAN_DIFF_RT_N").ok().and_then(|s| s.parse().ok()).unwrap_or(500);
    let seed: u64 = std::env::var("HD_LEAN_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let t0 = std::time::Instant::now();
    let only = std::env::var("HD_LEAN_DIFF_SUITES").unwrap_or_default();
    let out = Command::new(&exe)
        .args(["runtime", &seed.to_string(), &n.to_string()])
        .args(only.split_whitespace())
        .output()
        .unwrap();
    assert!(out.status.success(), "hddiff runtime failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lines = text.lines();
    let cases: usize = lines.next().unwrap().parse().unwrap();
    let data: Vec<Arg> =
        lines.next().unwrap_or("").split_whitespace().map(|t| Arg::Value(Felt::from_dec_str(t).unwrap())).collect();

    hd_lower::runtime::assert_current(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime"));

    let mut files: Vec<(String, String)> =
        hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(true)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("diff.cairo".into(), CHECK.into()));
    files.push((
        "lib.cairo".into(),
        "pub mod rt;\npub mod registry;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\npub mod diff;\n".into(),
    ));
    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd-lean-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_test".into(), files }.write(&dir).unwrap();
    let compiled = compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(&dir);
    let t1 = t0.elapsed();

    let func = compiled
        .program
        .funcs
        .iter()
        .find(|f| f.id.debug_name.as_deref() == Some("hd_test::diff::check"))
        .cloned()
        .expect("check in the Sierra program");
    let runner =
        SierraCasmRunner::new(compiled.program.clone(), Some(compiled.metadata_config()), compiled.contracts_info.clone(), None)
            .unwrap();
    let (mut hp, ctx) = runner
        .prepare_starknet_context(&func, vec![Arg::Array(data)], Some(usize::MAX / 4), StarknetState::default())
        .unwrap();
    let res = runner.run_function_with_prepared_starknet_context(&func, &mut hp, ctx).unwrap();
    eprintln!(
        "lean_diff: {cases} runtime cases (seed {seed}), generate + compile {:.1}s, run {:.1}s",
        t1.as_secs_f64(),
        (t0.elapsed() - t1).as_secs_f64()
    );
    let bad: Vec<Felt> = match res.value {
        RunResultValue::Success(v) => {
            let [start, end] = v.as_slice() else { panic!("unexpected return shape {v:?}") };
            let s: usize = start.to_string().parse().unwrap();
            let e: usize = end.to_string().parse().unwrap();
            (s..e).map(|i| res.memory[i].unwrap_or_default()).collect()
        }
        RunResultValue::Panic(p) => panic!("check panicked: {p:?}"),
    };
    assert!(bad.is_empty(), "the Cairo runtime and the Lean model disagree on cases {bad:?} (see `hddiff runtime {seed} {n}`)");
}
