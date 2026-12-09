//! Foundry cheatcodes for test contracts (`hyperdrive test` on `*.t.sol`).
//!
//! Only test contracts use this module: their lowered code imports `shim`
//! as `rt`, which is the runtime with `call` and `staticcall` routed
//! through here. The contracts under test are compiled exactly as for
//! deployment. Never deployed: it uses the local runner's `testing`
//! cheat hints, which Starknet does not have.
//!
//! - A call to the cheatcode address `VM` (0x7109709E...) runs a cheatcode
//!   in the test contract's own frame. Cheatcodes that change who calls,
//!   when, or with what balance live here (prank, warp, roll, deal,
//!   expectRevert, expectEmit, load, store, addr, sign, label). Every other
//!   cheatcode goes to `HdVm`, a Solidity contract deployed at `VM`
//!   (assertions, toString, assume, ...), whose fallback reverts with
//!   `HdUnsupportedCheatcode(bytes4)`.
//! - Every other call first applies a pending prank (the callee's
//!   `get_caller_address` is the pranked address), and is then checked
//!   against a pending expectRevert or expectEmit.
//!
//! State lives in the test contract's storage under namespace `NS`, so it
//! survives from `setUp` into each test, as in Foundry.

use core::num::traits::OverflowingAdd;
use core::poseidon::poseidon_hash_span;
use starknet::secp256_trait::{Secp256PointTrait, Secp256Trait};
use starknet::secp256k1::Secp256k1Point;
use starknet::syscalls::call_contract_syscall;
use starknet::{ContractAddress, SyscallResultTrait, get_contract_address, testing};
use crate::rt;
use crate::rt::bytes::{self, Bytes};
use crate::rt::ctx::{self, Ctx};
use crate::rt::env::{read_slot, write_slot};
use crate::rt::memory::{self, off32};

/// What test contracts import as `rt`: the runtime, except that `call` and
/// `staticcall` go through the cheatcode layer.
pub mod shim {
    pub use crate::rt::{
        Bytes, Ctx, Halt, abi, adapter, alias, blake2f, bls, bn254, bytes, create, ctx, entry, env, memory, pairing,
        precompile, ripemd, value, word,
    };

    pub mod call {
        pub use crate::rt::call::{delegate_entry, delegatecall};
        use crate::rt::Ctx;

        #[inline(never)]
        pub fn call(ref ctx: Ctx, g: u256, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
            crate::forge::call(ref ctx, g, a, v, i, isz, o, osz)
        }

        #[inline(never)]
        pub fn staticcall(ref ctx: Ctx, g: u256, a: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
            crate::forge::staticcall(ref ctx, g, a, i, isz, o, osz)
        }
    }
}

/// address(uint160(uint256(keccak256("hevm cheat code"))))
pub const VM: u256 = 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D;
/// console.log's address: address(uint160(uint88(bytes11("console.log"))))
const CONSOLE: u256 = 0x000000000000000000636F6e736F6c652e6c6f67;
/// Event key of a console.log call, for the runner.
const CONSOLE_KEY: felt252 = 'hd.console';
const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;
const NS: felt252 = 'hd.forge';
/// EVM storage slots (namespace 0) where warp and roll leave the block
/// context, so the runner carries it from `setUp` into each test.
pub const SLOT_TIMESTAMP: u256 = 'hd.forge.timestamp';
pub const SLOT_NUMBER: u256 = 'hd.forge.number';
/// Where `deal` sends value it takes away.
const SINK: felt252 = 'hd.forge.sink';
/// The local runner's admin account, which may mint the value token.
const ADMIN: felt252 = 1;
/// secp256k1 group order.
const N: u256 = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;

// Slots of NS.
const S_PRANK: u256 = 0; // 0 none, 1 next call, 2 until stopPrank
const S_PRANK_SENDER: u256 = 1;
const S_PRANK_ORIGIN: u256 = 2; // 0: unchanged
const S_EXPECT: u256 = 3; // 0 none, 1 any revert, 2 selector prefix, 3 exact data
const S_EXPECT_LEN: u256 = 4;
const S_EXPECT_DATA: u256 = 0x100; // + chunk index
const S_EMIT_N: u256 = 5;
const S_EMIT_FLAGS: u256 = 0x200; // + i: bit0..2 topics 1..3, bit3 data, bit4 emitter given
const S_EMIT_EMITTER: u256 = 0x300; // + i

// ---- entry from lowered code ----------------------------------------------

pub fn call(ref ctx: Ctx, g: u256, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    if a & LOW160 == VM {
        return cheat(ref ctx, g, false, v, i, isz, o, osz);
    }
    around(ref ctx, g, a, v, i, isz, o, osz, false)
}

pub fn staticcall(ref ctx: Ctx, g: u256, a: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    if a & LOW160 == VM {
        return cheat(ref ctx, g, true, 0, i, isz, o, osz);
    }
    if a & LOW160 == CONSOLE {
        // console.log: handed to the runner as an event of the test contract.
        if isz != 0 {
            memory::expand(ref ctx.mem, off32(i), off32(isz));
        }
        let input = ctx::read(ref ctx, i, isz);
        starknet::syscalls::emit_event_syscall(array![CONSOLE_KEY].span(), bytes::to_felts(@input).span())
            .unwrap_syscall();
        ctx::set_returndata(ref ctx, bytes::empty());
        return 1;
    }
    around(ref ctx, g, a, 0, i, isz, o, osz, true)
}

/// A call from the test contract to anything but the cheatcode address.
fn around(ref ctx: Ctx, g: u256, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256, is_static: bool) -> u256 {
    let expect = read_slot(NS, S_EXPECT);
    if expect != 0 {
        write_slot(NS, S_EXPECT, 0);
    }
    let n_emit: u32 = read_slot(NS, S_EMIT_N).try_into().unwrap();
    let mut expected: Array<(Span<felt252>, Span<felt252>)> = array![];
    if n_emit != 0 {
        write_slot(NS, S_EMIT_N, 0);
        // The test contract emitted the expected events itself; they are its last n_emit logs.
        let me = get_contract_address();
        let mut own: Array<(Span<felt252>, Span<felt252>)> = array![];
        let mut console: Array<Span<felt252>> = array![];
        while let Some(e) = testing::pop_log_raw(me) {
            let (k, d) = e;
            if k.len() == 1 && *k[0] == CONSOLE_KEY {
                console.append(d);
            } else {
                own.append(e);
            }
        }
        // Keep console output for the runner.
        for d in console {
            starknet::syscalls::emit_event_syscall(array![CONSOLE_KEY].span(), d).unwrap_syscall();
        }
        assert(own.len() >= n_emit, 'expectEmit: no event emitted');
        let mut k = own.len() - n_emit;
        while k < own.len() {
            expected.append(*own[k]);
            k += 1;
        }
    }
    let prank = read_slot(NS, S_PRANK);
    let ok = if prank != 0 {
        if prank == 1 {
            write_slot(NS, S_PRANK, 0);
        }
        pranked(ref ctx, a, v, i, isz, o, osz, is_static, read_slot(NS, S_PRANK_SENDER), read_slot(NS, S_PRANK_ORIGIN))
    } else if is_static {
        rt::call::staticcall(ref ctx, g, a, i, isz, o, osz)
    } else {
        rt::call::call(ref ctx, g, a, v, i, isz, o, osz)
    };
    if n_emit != 0 && ok == 1 {
        check_emits(expected.span(), a);
    }
    if expect != 0 {
        if ok == 1 {
            fail(array!['call did not revert as expected']);
        }
        let got = ctx.f.returndata;
        if !matches(expect, @got) {
            let want = expected_revert();
            let mut m = text(array!['Error != expected error: ']);
            push_revert(ref m, @got);
            push_text(ref m, array![' != ']);
            push_revert(ref m, @want);
            fail_with(bytes::finish(m));
        }
        // Foundry: the call counts as successful, with zeroed return data
        // the caller can decode.
        let mut z = bytes::builder();
        let mut k: u32 = 0;
        while k < 512 {
            bytes::push_chunk(ref z, 0);
            k += 1;
        }
        store_returndata(ref ctx, bytes::finish(z), o, osz);
        return 1;
    }
    ok
}

/// A call made as `sender` (prank). Resolution happens first, as this
/// contract, since the runtime keeps its own state in this contract's
/// storage; only the call itself is made under the pranked address.
fn pranked(ref ctx: Ctx, a: u256, v: u256, i: u256, isz: u256, o: u256, osz: u256, is_static: bool, sender: u256, origin: u256) -> u256 {
    let target = a & LOW160;
    if rt::precompile::is_precompile(target) {
        return if is_static { rt::call::staticcall(ref ctx, 0, a, i, isz, o, osz) } else { rt::call::call(ref ctx, 0, a, v, i, isz, o, osz) };
    }
    if isz != 0 {
        memory::expand(ref ctx.mem, off32(i), off32(isz));
    }
    if osz != 0 {
        memory::expand(ref ctx.mem, off32(o), off32(osz));
    }
    let input = ctx::read(ref ctx, i, isz);
    let (addr, is_contract, _) = rt::alias::resolve_adapter(target);
    let (who, _) = rt::alias::resolve(sender);
    let token = rt::alias::value_token();
    let me = get_contract_address();
    let old_origin = starknet::get_execution_info().tx_info.account_contract_address;
    testing::set_contract_address(as_addr(who));
    if origin != 0 {
        let (o_addr, _) = rt::alias::resolve(origin);
        testing::set_account_contract_address(as_addr(o_addr));
    }
    let (ok, data) = if !is_contract {
        if v == 0 {
            (true, bytes::empty())
        } else if !rt::alias::can_pay(addr, target) {
            (false, bytes::empty())
        } else {
            (token_call(token, selector!("transfer"), array![addr, v.low.into(), v.high.into()]), bytes::empty())
        }
    } else {
        let sel = if is_static {
            selector!("__evm_staticcall")
        } else if v != 0 {
            assert(token_call(token, selector!("approve"), array![addr, v.low.into(), v.high.into()]), 'prank: approve failed');
            selector!("__evm_call_value")
        } else {
            selector!("__evm_call")
        };
        let enc = bytes::to_felts(@input);
        let mut args = array![enc.len().into()];
        args.append_span(enc.span());
        if v != 0 {
            args.append(v.low.into());
            args.append(v.high.into());
        }
        decode(call_contract_syscall(as_addr(addr), sel, args.span()))
    };
    testing::set_contract_address(me);
    if origin != 0 {
        testing::set_account_contract_address(old_origin);
    }
    store_returndata(ref ctx, data, o, osz);
    if ok { 1 } else { 0 }
}

// ---- cheatcodes -------------------------------------------------------------

/// A call to the cheatcode address. Returns the call's success flag.
fn cheat(ref ctx: Ctx, g: u256, is_static: bool, v: u256, i: u256, isz: u256, o: u256, osz: u256) -> u256 {
    if isz != 0 {
        memory::expand(ref ctx.mem, off32(i), off32(isz));
    }
    if osz != 0 {
        memory::expand(ref ctx.mem, off32(o), off32(osz));
    }
    let input = ctx::read(ref ctx, i, isz);
    let sel = bytes::load_word(@input, 0).high / 0x1000000000000000000000000; // top 4 bytes
    let mut out: Array<u256> = array![];
    if sel == 0xca669fa7 { // prank(address)
        set_prank(1, arg(@input, 0), 0);
    } else if sel == 0x47e50cce { // prank(address,address)
        set_prank(1, arg(@input, 0), arg(@input, 1));
    } else if sel == 0x06447d56 { // startPrank(address)
        set_prank(2, arg(@input, 0), 0);
    } else if sel == 0x45b56078 { // startPrank(address,address)
        set_prank(2, arg(@input, 0), arg(@input, 1));
    } else if sel == 0x90c5013b { // stopPrank()
        write_slot(NS, S_PRANK, 0);
    } else if sel == 0xe5d6bf02 { // warp(uint256)
        let t = arg(@input, 0);
        testing::set_block_timestamp(t.try_into().expect('warp: timestamp > u64'));
        write_slot(0, SLOT_TIMESTAMP, t);
    } else if sel == 0x1f7b4f30 { // roll(uint256)
        let n = arg(@input, 0);
        testing::set_block_number(n.try_into().expect('roll: block number > u64'));
        write_slot(0, SLOT_NUMBER, n);
    } else if sel == 0xc88a5e6d { // deal(address,uint256)
        place_account(arg(@input, 0));
        deal(arg(@input, 0), arg(@input, 1));
    } else if sel == 0xf4844814 { // expectRevert()
        write_slot(NS, S_EXPECT, 1);
    } else if sel == 0xc31eb0e0 { // expectRevert(bytes4)
        write_slot(NS, S_EXPECT, 2);
        let mut b = bytes::builder();
        let s = arg(@input, 0).high / 0x1000000000000000000000000;
        push_be(ref b, s.into(), 4);
        store_expected(@bytes::finish(b));
    } else if sel == 0xf28dceb3 { // expectRevert(bytes)
        write_slot(NS, S_EXPECT, 3);
        store_expected(@abi_bytes(@input, 0));
    } else if sel == 0x440ed10d { // expectEmit()
        push_emit(0xf, 0);
    } else if sel == 0x86b9620d { // expectEmit(address)
        push_emit(0x1f, arg(@input, 0));
    } else if sel == 0x491cc7c2 { // expectEmit(bool,bool,bool,bool)
        push_emit(flags(arg(@input, 0), arg(@input, 1), arg(@input, 2), arg(@input, 3)), 0);
    } else if sel == 0x81bad6f3 { // expectEmit(bool,bool,bool,bool,address)
        push_emit(flags(arg(@input, 0), arg(@input, 1), arg(@input, 2), arg(@input, 3)) + 0x10, arg(@input, 4));
    } else if sel == 0x667f9d70 { // load(address,bytes32)
        out.append(as_contract(arg(@input, 0), true, arg(@input, 1), 0));
    } else if sel == 0x70ca10bb { // store(address,bytes32,bytes32)
        as_contract(arg(@input, 0), false, arg(@input, 1), arg(@input, 2));
    } else if sel == 0xc657c718 { // label(address,string): labels are for traces
        place_account(arg(@input, 0));
    } else if sel == 0xffa18649 { // addr(uint256)
        let a = addr_of(arg(@input, 0));
        place_account(a);
        out.append(a);
    } else if sel == 0xe341eaa4 { // sign(uint256,bytes32)
        let (v_, r, s) = sign(arg(@input, 0), arg(@input, 1));
        out.append(v_);
        out.append(r);
        out.append(s);
    } else if sel == 0x4049ddd2 { // chainId(uint256)
        testing::set_chain_id(arg(@input, 0).try_into().expect('chainId: > felt252'));
    } else {
        // Assertions and other pure cheatcodes, else unsupported.
        match pure_cheat(sel, @input) {
            Option::Some(data) => {
                store_returndata(ref ctx, data, o, osz);
                return 1;
            },
            Option::None => unsupported(sel),
        }
    }
    let mut b = bytes::builder();
    for w in out {
        bytes::push_chunk(ref b, w.high);
        bytes::push_chunk(ref b, w.low);
    }
    store_returndata(ref ctx, bytes::finish(b), o, osz);
    1
}

fn arg(input: @Bytes, k: u32) -> u256 {
    bytes::load_word(input, 4 + 32 * k)
}

fn set_prank(mode: u256, sender: u256, origin: u256) {
    place_account(sender);
    write_slot(NS, S_PRANK, mode);
    write_slot(NS, S_PRANK_SENDER, sender & LOW160);
    write_slot(NS, S_PRANK_ORIGIN, origin & LOW160);
}

fn flags(t1: u256, t2: u256, t3: u256, d: u256) -> u256 {
    (if t1 != 0 { 1 } else { 0 }) + (if t2 != 0 { 2 } else { 0 }) + (if t3 != 0 { 4 } else { 0 })
        + (if d != 0 { 8 } else { 0 })
}

fn push_emit(f: u256, emitter: u256) {
    let n = read_slot(NS, S_EMIT_N);
    write_slot(NS, S_EMIT_FLAGS + n, f);
    write_slot(NS, S_EMIT_EMITTER + n, emitter & LOW160);
    write_slot(NS, S_EMIT_N, n + 1);
}

/// The expected events must appear, in order, among the logs the call left
/// at their emitter (given, else the called contract). Topic 0 and the
/// number of topics always count; topics 1..3 and data as flagged.
fn check_emits(expected: Span<(Span<felt252>, Span<felt252>)>, callee: u256) {
    let mut cache_addr: felt252 = 0;
    let mut actual: Array<(Span<felt252>, Span<felt252>)> = array![];
    let mut next = 0;
    let mut k = 0;
    while k < expected.len() {
        let f = read_slot(NS, S_EMIT_FLAGS + k.into());
        let e = read_slot(NS, S_EMIT_EMITTER + k.into());
        let who = if f & 0x10 != 0 { e } else { callee & LOW160 };
        let (addr, _) = rt::alias::resolve(who);
        if addr != cache_addr {
            cache_addr = addr;
            actual = array![];
            next = 0;
            while let Some(ev) = testing::pop_log_raw(as_addr(addr)) {
                actual.append(ev);
            }
        }
        let (wk, wd) = *expected[k];
        let mut found = false;
        while next < actual.len() && !found {
            let (gk, gd) = *actual[next];
            next += 1;
            found = same_event(wk, wd, gk, gd, f);
        }
        if !found {
            fail(array!['log != expected log']);
        }
        k += 1;
    }
}

fn same_event(wk: Span<felt252>, wd: Span<felt252>, gk: Span<felt252>, gd: Span<felt252>, f: u256) -> bool {
    if wk.len() != gk.len() {
        return false;
    }
    // Keys are topics as (high, low) pairs.
    let mut t = 0;
    while t < wk.len() / 2 {
        let check = t == 0 || (t <= 3 && (f & pow2(t - 1)) != 0);
        if check && (*wk[2 * t] != *gk[2 * t] || *wk[2 * t + 1] != *gk[2 * t + 1]) {
            return false;
        }
        t += 1;
    }
    if f & 8 != 0 {
        if wd.len() != gd.len() {
            return false;
        }
        let mut j = 0;
        while j < wd.len() {
            if *wd[j] != *gd[j] {
                return false;
            }
            j += 1;
        }
    }
    true
}

fn pow2(n: u32) -> u256 {
    if n == 0 { 1 } else if n == 1 { 2 } else { 4 }
}

fn store_expected(b: @Bytes) {
    write_slot(NS, S_EXPECT_LEN, b.len.into());
    let mut k = 0;
    for c in b.chunks {
        write_slot(NS, S_EXPECT_DATA + k, (*c).into());
        k += 1;
    }
}

fn expected_revert() -> Bytes {
    let len: u32 = read_slot(NS, S_EXPECT_LEN).try_into().unwrap();
    let mut chunks: Array<u128> = array![];
    let mut k: u32 = 0;
    while k < (len + 15) / 16 {
        chunks.append(read_slot(NS, S_EXPECT_DATA + k.into()).try_into().unwrap());
        k += 1;
    }
    Bytes { chunks: chunks.span(), len }
}

/// Does revert data `got` satisfy the pending expectRevert?
fn matches(mode: u256, got: @Bytes) -> bool {
    if mode == 1 {
        return true;
    }
    let want = expected_revert();
    if mode == 2 {
        // A selector: the revert data's first four bytes.
        return got.len >= 4 && bytes::chunk_at(got, 0) / 0x1000000000000000000000000 == bytes::chunk_at(@want, 0) / 0x1000000000000000000000000;
    }
    if eq(got, @want) {
        return true;
    }
    // expectRevert(bytes("message")) also matches `Error(string)` with that message.
    if got.len >= 68 && bytes::chunk_at(got, 0) / 0x1000000000000000000000000 == 0x08c379a0 {
        let msg = abi_bytes(got, 0);
        return eq(@msg, @want);
    }
    false
}

fn eq(a: @Bytes, b: @Bytes) -> bool {
    if a.len != b.len {
        return false;
    }
    let mut k = 0;
    while k < a.chunks.len() {
        if *a.chunks[k] != *b.chunks[k] {
            return false;
        }
        k += 1;
    }
    true
}

/// The `bytes`/`string` argument whose head is word `k` of ABI data that
/// starts after a 4-byte selector.
fn abi_bytes(data: @Bytes, k: u32) -> Bytes {
    let off: u32 = bytes::load_word(data, 4 + 32 * k).try_into().expect('cheatcode: bad offset');
    let len: u32 = bytes::load_word(data, 4 + off).try_into().expect('cheatcode: bad length');
    let start = 4 + off + 32;
    let mut b = bytes::builder();
    let mut j = 0;
    while j < len {
        bytes::push(ref b, bytes::byte_at(data, start + j));
        j += 1;
    }
    bytes::finish(b)
}

/// deal(who, amount): set the value-token balance of `who` to `amount`,
/// minting as the runner's admin or moving the excess away.
fn deal(who: u256, amount: u256) {
    let (addr, _) = rt::alias::resolve(who & LOW160);
    let token = rt::alias::value_token();
    assert(token != 0, 'deal: no value token');
    let bal = rt::value::balance_of(addr);
    let me = get_contract_address();
    if amount > bal {
        testing::set_contract_address(as_addr(ADMIN));
        let d = amount - bal;
        call_contract_syscall(as_addr(token), selector!("mint"), array![addr, d.low.into(), d.high.into()].span())
            .unwrap_syscall();
    } else if amount < bal {
        testing::set_contract_address(as_addr(addr));
        let d = bal - amount;
        call_contract_syscall(as_addr(token), selector!("transfer"), array![SINK, d.low.into(), d.high.into()].span())
            .unwrap_syscall();
    }
    testing::set_contract_address(me);
}

/// load/store: read or write an EVM storage slot of another contract (in
/// hyperdrive's storage mapping), by running the access as that contract.
fn as_contract(who: u256, read: bool, slot: u256, value: u256) -> u256 {
    let (addr, _) = rt::alias::resolve(who & LOW160);
    let me = get_contract_address();
    testing::set_contract_address(as_addr(addr));
    let r = if read {
        read_slot(0, slot)
    } else {
        write_slot(0, slot, value);
        0
    };
    testing::set_contract_address(me);
    r
}

/// An address a test names (makeAddr, deal, label, prank) is an account,
/// as in Foundry, where any address can hold and receive value: this test
/// contract's class is placed there unless a contract is registered under
/// the alias or something is deployed at its number, so rt::alias::can_pay
/// accepts it as a payee. On a network only real accounts are payees.
fn place_account(a: u256) {
    let (addr, is_contract) = rt::alias::resolve(a & LOW160);
    if is_contract || addr == 0 {
        return;
    }
    let at = as_addr(addr);
    let class: felt252 = starknet::syscalls::get_class_hash_at_syscall(at).unwrap_syscall().into();
    if class != 0 {
        return;
    }
    let me = get_contract_address();
    let mine = starknet::syscalls::get_class_hash_at_syscall(me).unwrap_syscall();
    testing::set_contract_address(at);
    starknet::syscalls::replace_class_syscall(mine).unwrap_syscall();
    testing::set_contract_address(me);
}

/// addr(pk): the Ethereum address of secp256k1 private key `pk`.
fn addr_of(pk: u256) -> u256 {
    assert(pk != 0 && pk < N, 'addr: invalid private key');
    let g = Secp256Trait::<Secp256k1Point>::get_generator_point();
    let p = g.mul(pk).unwrap_syscall();
    let a: starknet::EthAddress = starknet::eth_signature::public_key_point_to_eth_address(p);
    let f: felt252 = a.into();
    f.into()
}

/// sign(pk, digest) -> (v, r, s): a valid low-s ECDSA signature. The nonce
/// is derived from (pk, digest) with Poseidon, not RFC 6979, so the bytes
/// differ from Foundry's; any verifier accepts both.
fn sign(pk: u256, z: u256) -> (u256, u256, u256) {
    assert(pk != 0 && pk < N, 'sign: invalid private key');
    let n: NonZero<u256> = N.try_into().unwrap();
    let mut seed = poseidon_hash_span(array![pk.low.into(), pk.high.into(), z.low.into(), z.high.into()].span());
    loop {
        let k: u256 = seed.into() % N;
        if k != 0 {
            let g = Secp256Trait::<Secp256k1Point>::get_generator_point();
            let (x, y) = g.mul(k).unwrap_syscall().get_coordinates().unwrap_syscall();
            let r = x % N;
            if r != 0 {
                let kinv: u256 = core::math::u256_inv_mod(k, n).unwrap().into();
                let s = core::math::u256_mul_mod_n(kinv, add_mod_n(z % N, core::math::u256_mul_mod_n(r, pk, n)), n);
                if s != 0 {
                    let odd = y % 2 == 1;
                    // Low s (EIP-2): use n - s and the other parity.
                    let (s, odd) = if s > N / 2 { (N - s, !odd) } else { (s, odd) };
                    return (if odd { 28 } else { 27 }, r, s);
                }
            }
        }
        seed = poseidon_hash_span(array![seed].span());
    }
}

fn add_mod_n(a: u256, b: u256) -> u256 {
    let (s, overflow) = a.overflowing_add(b);
    if overflow || s >= N {
        // On overflow the sum is s + 2^256, and s + 2^256 - N wraps to s - N.
        rt::word::sub(s, N)
    } else {
        s
    }
}

// ---- helpers ------------------------------------------------------------------

fn as_addr(a: felt252) -> ContractAddress {
    a.try_into().unwrap()
}

fn token_call(token: felt252, sel: felt252, args: Array<felt252>) -> bool {
    if token == 0 {
        return false;
    }
    match call_contract_syscall(as_addr(token), sel, args.span()) {
        Ok(ret) => ret.len() > 0 && *ret[0] != 0,
        Err(_) => false,
    }
}

/// A callee's result, as rt::call reads it.
fn decode(r: starknet::SyscallResult<Span<felt252>>) -> (bool, Bytes) {
    match r {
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
fn store_returndata(ref ctx: Ctx, data: Bytes, o: u256, osz: u256) {
    ctx::set_returndata(ref ctx, data);
    let n = if osz < ctx.f.returndata.len.into() { off32(osz) } else { ctx.f.returndata.len };
    if n > 0 {
        memory::copy_from_bytes(ref ctx.mem, off32(o), @ctx.f.returndata, 0, n);
    }
}

/// Fail the test: revert the test contract with `Error(message)`.
fn fail(parts: Array<felt252>) {
    fail_with(bytes::finish(text(parts)));
}

fn fail_with(msg: Bytes) {
    let mut b = bytes::builder();
    push_be(ref b, 0x08c379a0, 4);
    push_be(ref b, 0x20, 32);
    push_be(ref b, msg.len.into(), 32);
    let mut j = 0;
    while j < msg.len {
        bytes::push(ref b, bytes::byte_at(@msg, j));
        j += 1;
    }
    while j % 32 != 0 {
        bytes::push(ref b, 0);
        j += 1;
    }
    let mut data = array!['hd_revert'];
    data.append_span(bytes::to_felts(@bytes::finish(b)).span());
    core::panics::panic(data)
}

/// The low `n` bytes of `v`, big-endian.
fn push_be(ref b: bytes::Builder, v: u256, n: u32) {
    let mut k = n;
    while k > 0 {
        k -= 1;
        let byte = if k >= 32 { 0 } else { (v / pow256(k)) & 0xff };
        bytes::push(ref b, byte.try_into().unwrap());
    }
}

fn pow256(k: u32) -> u256 {
    let mut r: u256 = 1;
    let mut j = 0;
    while j < k {
        r = r * 0x100;
        j += 1;
    }
    r
}

/// Short strings to bytes.
fn text(parts: Array<felt252>) -> bytes::Builder {
    let mut b = bytes::builder();
    push_text(ref b, parts);
    b
}

fn push_text(ref b: bytes::Builder, parts: Array<felt252>) {
    for p in parts {
        let w: u256 = p.into();
        let mut started = false;
        let mut k: u32 = 31;
        loop {
            let byte = (w / pow256(k)) & 0xff;
            if byte != 0 || started {
                started = true;
                bytes::push(ref b, byte.try_into().unwrap());
            }
            if k == 0 {
                break;
            }
            k -= 1;
        }
    }
}

/// Revert data for a message: the text of `Error(string)`, else 0x-hex.
fn push_revert(ref b: bytes::Builder, data: @Bytes) {
    if data.len >= 68 && bytes::chunk_at(data, 0) / 0x1000000000000000000000000 == 0x08c379a0 {
        let msg = abi_bytes(data, 0);
        let mut j = 0;
        while j < msg.len {
            bytes::push(ref b, bytes::byte_at(@msg, j));
            j += 1;
        }
        return;
    }
    push_text(ref b, array!['0x']);
    let digits: ByteArray = "0123456789abcdef";
    let mut j = 0;
    while j < data.len {
        let x = bytes::byte_at(data, j);
        bytes::push(ref b, digits[(x / 16).into()]);
        bytes::push(ref b, digits[(x % 16).into()]);
        j += 1;
    }
}

// ---- pure cheatcodes: assertions, toString, assume, ... ------------------------
//
// Each is a code `op * 10000 + kind * 100 + flags` (flags: 1 has an error
// message, 2 decimals). The table is generated from the signatures by
// scripts/forge-std-mini.py. Messages are Foundry's:
// `assertion failed: 1 != 2`, or `<err>: 1 != 2`.

const K_BOOL: u32 = 1;
const K_INT: u32 = 3;
const K_ADDRESS: u32 = 4;
const K_BYTES32: u32 = 5;
const K_STRING: u32 = 6;
const K_BYTES: u32 = 7;
/// HdAssumeRejected(): vm.assume(false); the runner skips the input.
const ASSUME_REJECTED: u256 = 0x5188fb50;
/// HdUnsupportedCheatcode(bytes4)
const UNSUPPORTED: u256 = 0x5436132b;
/// Foundry's default CREATE2 deployer.
const CREATE2_DEPLOYER: u256 = 0x4e59b44847b379578588920cA78FbF26c0B4956C;

/// The returndata of a pure cheatcode, or `None` if `sel` is not one.
fn pure_cheat(sel: u128, input: @Bytes) -> Option<Bytes> {
    let code = pure_code(sel);
    if code == 0 {
        return Option::None;
    }
    let op = code / 10000;
    let kind = (code / 100) % 100;
    let flags = code % 100;
    if op <= 10 {
        assertion(op, kind, flags, input);
        return Option::Some(bytes::empty());
    }
    if op == 20 {
        return Option::Some(abi_string(@show(kind, input, 0, false, 0)));
    }
    if op == 21 {
        if arg(input, 0) == 0 {
            revert_with(ASSUME_REJECTED, 0, false);
        }
        return Option::Some(bytes::empty());
    }
    if op == 24 {
        return Option::Some(bytes::empty());
    }
    let w = if op == 22 {
        rt::env::timestamp()
    } else if op == 23 {
        rt::env::number()
    } else if op == 25 {
        create_address(arg(input, 0) & LOW160, arg(input, 1))
    } else if op == 26 {
        create2_address(arg(input, 2) & LOW160, arg(input, 0), arg(input, 1))
    } else {
        create2_address(CREATE2_DEPLOYER, arg(input, 0), arg(input, 1))
    };
    Option::Some(word_bytes(w))
}

fn unsupported(sel: u128) {
    revert_with(UNSUPPORTED, u256 { low: 0, high: sel * 0x1000000000000000000000000 }, true)
}

/// Revert with a 4-byte selector and, if `with_word`, one word.
fn revert_with(sel: u256, w: u256, with_word: bool) {
    let mut b = bytes::builder();
    push_be(ref b, sel, 4);
    if with_word {
        push_be(ref b, w, 32);
    }
    let mut data = array!['hd_revert'];
    data.append_span(bytes::to_felts(@bytes::finish(b)).span());
    core::panics::panic(data)
}

fn word_bytes(w: u256) -> Bytes {
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, w.high);
    bytes::push_chunk(ref b, w.low);
    bytes::finish(b)
}

fn assertion(op: u32, kind: u32, flags: u32, input: @Bytes) {
    let has_err = flags & 1 != 0;
    let dec = flags & 2 != 0;
    if op == 7 || op == 8 {
        // assertTrue / assertFalse
        if (arg(input, 0) != 0) != (op == 7) {
            fail_assert(input, has_err, 1, "");
        }
        return;
    }
    let approx = op >= 9;
    let n_values: u32 = 2 + (if approx { 1 } else { 0 }) + (if dec { 1 } else { 0 });
    let d: u256 = if dec { arg(input, n_values - 1) } else { 0 };
    let l = arg(input, 0);
    let r = arg(input, 1);
    let signed = kind == K_INT;
    if op == 9 {
        // assertApproxEqAbs(l, r, maxDelta)
        let delta = abs_diff(l, r, signed);
        let max = arg(input, 2);
        if delta > max {
            let mut m = show(kind, input, 0, dec, d);
            m.append(@" !~= ");
            m.append(@show(kind, input, 1, dec, d));
            m.append(@" (max delta: ");
            m.append(@decimal(max, d));
            m.append(@", real delta: ");
            m.append(@decimal(delta, d));
            m.append(@")");
            fail_assert(input, has_err, n_values, m);
        }
        return;
    }
    if op == 10 {
        // assertApproxEqRel(l, r, maxPercentDelta), 1e18 = 100%
        let delta = abs_diff(l, r, signed);
        let r_abs = if signed { magnitude(r) } else { r };
        if r_abs == 0 {
            if l != r {
                fail_pair(input, kind, has_err, n_values, dec, d, "!=");
            }
            return;
        }
        let rel = delta * 1000000000000000000 / r_abs;
        let max = arg(input, 2);
        if rel > max {
            let mut m = show(kind, input, 0, dec, d);
            m.append(@" !~= ");
            m.append(@show(kind, input, 1, dec, d));
            m.append(@" (max delta: ");
            m.append(@decimal(max * 100, 18));
            m.append(@"%, real delta: ");
            m.append(@decimal(rel * 100, 18));
            m.append(@"%)");
            fail_assert(input, has_err, n_values, m);
        }
        return;
    }
    if op == 1 && !same(kind, input) {
        fail_pair(input, kind, has_err, n_values, dec, d, "!=");
    } else if op == 2 && same(kind, input) {
        fail_pair(input, kind, has_err, n_values, dec, d, "==");
    } else if op == 3 && !less(r, l, signed) {
        fail_pair(input, kind, has_err, n_values, dec, d, "<=");
    } else if op == 4 && less(l, r, signed) {
        fail_pair(input, kind, has_err, n_values, dec, d, "<");
    } else if op == 5 && !less(l, r, signed) {
        fail_pair(input, kind, has_err, n_values, dec, d, ">=");
    } else if op == 6 && less(r, l, signed) {
        fail_pair(input, kind, has_err, n_values, dec, d, ">");
    }
}

/// Fail with `<left> <op> <right>`.
fn fail_pair(input: @Bytes, kind: u32, has_err: bool, err_k: u32, dec: bool, d: u256, op: ByteArray) {
    let mut m = show(kind, input, 0, dec, d);
    m.append_byte(' ');
    m.append(@op);
    m.append_byte(' ');
    m.append(@show(kind, input, 1, dec, d));
    fail_assert(input, has_err, err_k, m);
}

/// Fail with `assertion failed[: msg]`, or `err[: msg]` when the call
/// has a non-empty error message at head `err_k`.
fn fail_assert(input: @Bytes, has_err: bool, err_k: u32, msg: ByteArray) {
    let mut s: ByteArray = if has_err {
        to_ba(@abi_bytes(input, err_k))
    } else {
        ""
    };
    if s.len() == 0 {
        s = "assertion failed";
    }
    if msg.len() != 0 {
        s.append(@": ");
        s.append(@msg);
    }
    fail_with(from_ba(@s));
}

/// Are the two values (heads 0 and 1) equal?
fn same(kind: u32, input: @Bytes) -> bool {
    if kind == K_STRING || kind == K_BYTES {
        return eq(@abi_bytes(input, 0), @abi_bytes(input, 1));
    }
    if kind > 10 {
        let a = abi_words(input, 0);
        let b = abi_words(input, 1);
        if a.len() != b.len() {
            return false;
        }
        let mut j = 0;
        while j < a.len() {
            if *a[j] != *b[j] {
                return false;
            }
            j += 1;
        }
        return true;
    }
    arg(input, 0) == arg(input, 1)
}

fn less(a: u256, b: u256, signed: bool) -> bool {
    if signed {
        rt::word::slt(a, b) == 1
    } else {
        a < b
    }
}

fn magnitude(v: u256) -> u256 {
    if rt::word::is_neg(v) {
        rt::word::neg(v)
    } else {
        v
    }
}

fn abs_diff(a: u256, b: u256, signed: bool) -> u256 {
    if signed && rt::word::is_neg(a) != rt::word::is_neg(b) {
        return magnitude(a) + magnitude(b);
    }
    if less(a, b, signed) {
        rt::word::sub(b, a)
    } else {
        rt::word::sub(a, b)
    }
}

/// The words of the array whose head is `k`.
fn abi_words(data: @Bytes, k: u32) -> Span<u256> {
    let off: u32 = arg(data, k).try_into().expect('cheatcode: bad offset');
    let n: u32 = bytes::load_word(data, 4 + off).try_into().expect('cheatcode: bad length');
    let mut out = array![];
    let mut j = 0;
    while j < n {
        out.append(bytes::load_word(data, 4 + off + 32 + 32 * j));
        j += 1;
    }
    out.span()
}

/// The value at head `k`, as Foundry prints it.
fn show(kind: u32, input: @Bytes, k: u32, dec: bool, d: u256) -> ByteArray {
    if kind == K_STRING {
        return to_ba(@abi_bytes(input, k));
    }
    if kind == K_BYTES {
        return hex_bytes(@abi_bytes(input, k));
    }
    if kind > 10 {
        let mut s: ByteArray = "[";
        let ws = abi_words(input, k);
        let mut j = 0;
        while j < ws.len() {
            if j > 0 {
                s.append(@", ");
            }
            s.append(@show_word(kind - 10, *ws[j], false, 0));
            j += 1;
        }
        s.append_byte(']');
        return s;
    }
    show_word(kind, arg(input, k), dec, d)
}

fn show_word(kind: u32, w: u256, dec: bool, d: u256) -> ByteArray {
    if kind == K_BOOL {
        return if w != 0 {
            "true"
        } else {
            "false"
        };
    }
    if kind == K_ADDRESS {
        return checksummed(w & LOW160);
    }
    if kind == K_BYTES32 {
        let mut b = bytes::builder();
        push_be(ref b, w, 32);
        return hex_bytes(@bytes::finish(b));
    }
    let d = if dec {
        d
    } else {
        0
    };
    if kind == K_INT && rt::word::is_neg(w) {
        let mut s: ByteArray = "-";
        s.append(@decimal(magnitude(w), d));
        return s;
    }
    decimal(w, d)
}

/// `v` in decimal, with `d` decimals (`1.500000` for v = 1500000, d = 6).
fn decimal(v: u256, d: u256) -> ByteArray {
    if d == 0 {
        return digits(v, 0);
    }
    let d32: u32 = d.try_into().expect('decimals: too many');
    let unit = rt::word::exp(10, d);
    let mut s = digits(v / unit, 0);
    s.append_byte('.');
    s.append(@digits(v % unit, d32));
    s
}

/// `v` in decimal, left-padded with zeros to at least `width` digits.
fn digits(v: u256, width: u32) -> ByteArray {
    let mut rev: Array<u8> = array![];
    let mut x = v;
    while x != 0 {
        let digit: u8 = (x % 10).try_into().unwrap();
        rev.append(digit + '0');
        x /= 10;
    }
    while rev.len() < width || rev.len() == 0 {
        rev.append('0');
    }
    let mut s: ByteArray = "";
    let mut j = rev.len();
    while j > 0 {
        j -= 1;
        s.append_byte(*rev[j]);
    }
    s
}

fn nibble(x: u8) -> u8 {
    if x < 10 {
        '0' + x
    } else {
        'a' + x - 10
    }
}

fn hex_bytes(b: @Bytes) -> ByteArray {
    let mut s: ByteArray = "0x";
    let mut j = 0;
    while j < b.len {
        let x = bytes::byte_at(b, j);
        s.append_byte(nibble(x / 16));
        s.append_byte(nibble(x % 16));
        j += 1;
    }
    s
}

/// EIP-55: a hex letter is upper case where the keccak of the lower-case
/// hex address has a nibble >= 8.
fn checksummed(a: u256) -> ByteArray {
    let mut lower: ByteArray = "";
    let mut k: u32 = 20;
    while k > 0 {
        k -= 1;
        let x: u8 = ((a / pow256(k)) & 0xff).try_into().unwrap();
        lower.append_byte(nibble(x / 16));
        lower.append_byte(nibble(x % 16));
    }
    let h = keccak_ba(@lower);
    let mut s: ByteArray = "0x";
    let mut i: u32 = 0;
    while i < 40 {
        let c = lower[i];
        let hb: u8 = ((h / pow256(31 - i / 2)) & 0xff).try_into().unwrap();
        let hn = if i % 2 == 0 {
            hb / 16
        } else {
            hb % 16
        };
        s.append_byte(if c >= 'a' && hn >= 8 {
            c - 32
        } else {
            c
        });
        i += 1;
    }
    s
}

/// keccak256 of a ByteArray, as a big-endian word.
fn keccak_ba(s: @ByteArray) -> u256 {
    let h = core::keccak::compute_keccak_byte_array(s);
    u256 { low: core::integer::u128_byte_reverse(h.high), high: core::integer::u128_byte_reverse(h.low) }
}

fn keccak_bytes(b: @Bytes) -> u256 {
    keccak_ba(@to_ba(b))
}

/// The CREATE address: keccak256(rlp([deployer, nonce]))[12..].
fn create_address(deployer: u256, nonce: u256) -> u256 {
    let mut n = bytes::builder();
    let mut n_len: u32 = 1;
    if nonce == 0 {
        bytes::push(ref n, 0x80);
    } else if nonce < 0x80 {
        bytes::push(ref n, nonce.try_into().unwrap());
    } else {
        let mut len: u32 = 0;
        let mut t = nonce;
        while t != 0 {
            len += 1;
            t /= 0x100;
        }
        bytes::push(ref n, (0x80 + len).try_into().unwrap());
        push_be(ref n, nonce, len);
        n_len = len + 1;
    }
    let n = bytes::finish(n);
    let mut b = bytes::builder();
    bytes::push(ref b, (0xc0 + 21 + n_len).try_into().unwrap());
    bytes::push(ref b, 0x94);
    push_be(ref b, deployer, 20);
    let mut j = 0;
    while j < n.len {
        bytes::push(ref b, bytes::byte_at(@n, j));
        j += 1;
    }
    keccak_bytes(@bytes::finish(b)) & LOW160
}

/// The CREATE2 address: keccak256(0xff ++ deployer ++ salt ++ initCodeHash)[12..].
fn create2_address(deployer: u256, salt: u256, code_hash: u256) -> u256 {
    let mut b = bytes::builder();
    bytes::push(ref b, 0xff);
    push_be(ref b, deployer, 20);
    push_be(ref b, salt, 32);
    push_be(ref b, code_hash, 32);
    keccak_bytes(@bytes::finish(b)) & LOW160
}

/// ABI encoding of a single `string` return value.
fn abi_string(s: @ByteArray) -> Bytes {
    let mut b = bytes::builder();
    push_be(ref b, 0x20, 32);
    push_be(ref b, s.len().into(), 32);
    let mut j = 0;
    while j < s.len() {
        bytes::push(ref b, s[j]);
        j += 1;
    }
    while j % 32 != 0 {
        bytes::push(ref b, 0);
        j += 1;
    }
    bytes::finish(b)
}

fn to_ba(b: @Bytes) -> ByteArray {
    let mut s: ByteArray = "";
    let mut j = 0;
    while j < b.len {
        s.append_byte(bytes::byte_at(b, j));
        j += 1;
    }
    s
}

fn from_ba(s: @ByteArray) -> Bytes {
    let mut b = bytes::builder();
    let mut j = 0;
    while j < s.len() {
        bytes::push(ref b, s[j]);
        j += 1;
    }
    bytes::finish(b)
}

/// The code of a pure cheatcode selector, 0 if `sel` is not one.
fn pure_code(sel: u128) -> u32 {
    // BEGIN GENERATED TABLE
    if sel == 0x0c9fd581 { // assertTrue(bool)
        return 70100;
    }
    if sel == 0xa34edc03 { // assertTrue(bool,string)
        return 70101;
    }
    if sel == 0xa5982885 { // assertFalse(bool)
        return 80100;
    }
    if sel == 0x7ba04809 { // assertFalse(bool,string)
        return 80101;
    }
    if sel == 0xf7fe3477 { // assertEq(bool,bool)
        return 10100;
    }
    if sel == 0x4db19e7e { // assertEq(bool,bool,string)
        return 10101;
    }
    if sel == 0x98296c54 { // assertEq(uint256,uint256)
        return 10200;
    }
    if sel == 0x88b44c85 { // assertEq(uint256,uint256,string)
        return 10201;
    }
    if sel == 0xfe74f05b { // assertEq(int256,int256)
        return 10300;
    }
    if sel == 0x714a2f13 { // assertEq(int256,int256,string)
        return 10301;
    }
    if sel == 0x515361f6 { // assertEq(address,address)
        return 10400;
    }
    if sel == 0x2f2769d1 { // assertEq(address,address,string)
        return 10401;
    }
    if sel == 0x7c84c69b { // assertEq(bytes32,bytes32)
        return 10500;
    }
    if sel == 0xc1fa1ed0 { // assertEq(bytes32,bytes32,string)
        return 10501;
    }
    if sel == 0xf320d963 { // assertEq(string,string)
        return 10600;
    }
    if sel == 0x36f656d8 { // assertEq(string,string,string)
        return 10601;
    }
    if sel == 0x97624631 { // assertEq(bytes,bytes)
        return 10700;
    }
    if sel == 0xe24fed00 { // assertEq(bytes,bytes,string)
        return 10701;
    }
    if sel == 0x707df785 { // assertEq(bool[],bool[])
        return 11100;
    }
    if sel == 0xe48a8f8d { // assertEq(bool[],bool[],string)
        return 11101;
    }
    if sel == 0x975d5a12 { // assertEq(uint256[],uint256[])
        return 11200;
    }
    if sel == 0x5d18c73a { // assertEq(uint256[],uint256[],string)
        return 11201;
    }
    if sel == 0x711043ac { // assertEq(int256[],int256[])
        return 11300;
    }
    if sel == 0x191f1b30 { // assertEq(int256[],int256[],string)
        return 11301;
    }
    if sel == 0x3868ac34 { // assertEq(address[],address[])
        return 11400;
    }
    if sel == 0x3e9173c5 { // assertEq(address[],address[],string)
        return 11401;
    }
    if sel == 0x0cc9ee84 { // assertEq(bytes32[],bytes32[])
        return 11500;
    }
    if sel == 0xe03e9177 { // assertEq(bytes32[],bytes32[],string)
        return 11501;
    }
    if sel == 0x236e4d66 { // assertNotEq(bool,bool)
        return 20100;
    }
    if sel == 0x1091a261 { // assertNotEq(bool,bool,string)
        return 20101;
    }
    if sel == 0xb7909320 { // assertNotEq(uint256,uint256)
        return 20200;
    }
    if sel == 0x98f9bdbd { // assertNotEq(uint256,uint256,string)
        return 20201;
    }
    if sel == 0xf4c004e3 { // assertNotEq(int256,int256)
        return 20300;
    }
    if sel == 0x4724c5b9 { // assertNotEq(int256,int256,string)
        return 20301;
    }
    if sel == 0xb12e1694 { // assertNotEq(address,address)
        return 20400;
    }
    if sel == 0x8775a591 { // assertNotEq(address,address,string)
        return 20401;
    }
    if sel == 0x898e83fc { // assertNotEq(bytes32,bytes32)
        return 20500;
    }
    if sel == 0xb2332f51 { // assertNotEq(bytes32,bytes32,string)
        return 20501;
    }
    if sel == 0x6a8237b3 { // assertNotEq(string,string)
        return 20600;
    }
    if sel == 0x78bdcea7 { // assertNotEq(string,string,string)
        return 20601;
    }
    if sel == 0x3cf78e28 { // assertNotEq(bytes,bytes)
        return 20700;
    }
    if sel == 0x9507540e { // assertNotEq(bytes,bytes,string)
        return 20701;
    }
    if sel == 0x286fafea { // assertNotEq(bool[],bool[])
        return 21100;
    }
    if sel == 0x62c6f9fb { // assertNotEq(bool[],bool[],string)
        return 21101;
    }
    if sel == 0x56f29cba { // assertNotEq(uint256[],uint256[])
        return 21200;
    }
    if sel == 0x9a7fbd8f { // assertNotEq(uint256[],uint256[],string)
        return 21201;
    }
    if sel == 0x0b72f4ef { // assertNotEq(int256[],int256[])
        return 21300;
    }
    if sel == 0xd3977322 { // assertNotEq(int256[],int256[],string)
        return 21301;
    }
    if sel == 0x46d0b252 { // assertNotEq(address[],address[])
        return 21400;
    }
    if sel == 0x72c7e0b5 { // assertNotEq(address[],address[],string)
        return 21401;
    }
    if sel == 0x0603ea68 { // assertNotEq(bytes32[],bytes32[])
        return 21500;
    }
    if sel == 0xb873634c { // assertNotEq(bytes32[],bytes32[],string)
        return 21501;
    }
    if sel == 0xdb07fcd2 { // assertGt(uint256,uint256)
        return 30200;
    }
    if sel == 0xd9a3c4d2 { // assertGt(uint256,uint256,string)
        return 30201;
    }
    if sel == 0x5a362d45 { // assertGt(int256,int256)
        return 30300;
    }
    if sel == 0xf8d33b9b { // assertGt(int256,int256,string)
        return 30301;
    }
    if sel == 0xa8d4d1d9 { // assertGe(uint256,uint256)
        return 40200;
    }
    if sel == 0xe25242c0 { // assertGe(uint256,uint256,string)
        return 40201;
    }
    if sel == 0x0a30b771 { // assertGe(int256,int256)
        return 40300;
    }
    if sel == 0xa84328dd { // assertGe(int256,int256,string)
        return 40301;
    }
    if sel == 0xb12fc005 { // assertLt(uint256,uint256)
        return 50200;
    }
    if sel == 0x65d5c135 { // assertLt(uint256,uint256,string)
        return 50201;
    }
    if sel == 0x3e914080 { // assertLt(int256,int256)
        return 50300;
    }
    if sel == 0x9ff531e3 { // assertLt(int256,int256,string)
        return 50301;
    }
    if sel == 0x8466f415 { // assertLe(uint256,uint256)
        return 60200;
    }
    if sel == 0xd17d4b0d { // assertLe(uint256,uint256,string)
        return 60201;
    }
    if sel == 0x95fd154e { // assertLe(int256,int256)
        return 60300;
    }
    if sel == 0x4dfe692c { // assertLe(int256,int256,string)
        return 60301;
    }
    if sel == 0x27af7d9c { // assertEqDecimal(uint256,uint256,uint256)
        return 10202;
    }
    if sel == 0xd0cbbdef { // assertEqDecimal(uint256,uint256,uint256,string)
        return 10203;
    }
    if sel == 0x48016c04 { // assertEqDecimal(int256,int256,uint256)
        return 10302;
    }
    if sel == 0x7e77b0c5 { // assertEqDecimal(int256,int256,uint256,string)
        return 10303;
    }
    if sel == 0x669efca7 { // assertNotEqDecimal(uint256,uint256,uint256)
        return 20202;
    }
    if sel == 0xf5a55558 { // assertNotEqDecimal(uint256,uint256,uint256,string)
        return 20203;
    }
    if sel == 0x14e75680 { // assertNotEqDecimal(int256,int256,uint256)
        return 20302;
    }
    if sel == 0x33949f0b { // assertNotEqDecimal(int256,int256,uint256,string)
        return 20303;
    }
    if sel == 0xeccd2437 { // assertGtDecimal(uint256,uint256,uint256)
        return 30202;
    }
    if sel == 0x64949a8d { // assertGtDecimal(uint256,uint256,uint256,string)
        return 30203;
    }
    if sel == 0x78611f0e { // assertGtDecimal(int256,int256,uint256)
        return 30302;
    }
    if sel == 0x04a5c7ab { // assertGtDecimal(int256,int256,uint256,string)
        return 30303;
    }
    if sel == 0x3d1fe08a { // assertGeDecimal(uint256,uint256,uint256)
        return 40202;
    }
    if sel == 0x8bff9133 { // assertGeDecimal(uint256,uint256,uint256,string)
        return 40203;
    }
    if sel == 0xdc28c0f1 { // assertGeDecimal(int256,int256,uint256)
        return 40302;
    }
    if sel == 0x5df93c9b { // assertGeDecimal(int256,int256,uint256,string)
        return 40303;
    }
    if sel == 0x2077337e { // assertLtDecimal(uint256,uint256,uint256)
        return 50202;
    }
    if sel == 0xa972d037 { // assertLtDecimal(uint256,uint256,uint256,string)
        return 50203;
    }
    if sel == 0xdbe8d88b { // assertLtDecimal(int256,int256,uint256)
        return 50302;
    }
    if sel == 0x40f0b4e0 { // assertLtDecimal(int256,int256,uint256,string)
        return 50303;
    }
    if sel == 0xc304aab7 { // assertLeDecimal(uint256,uint256,uint256)
        return 60202;
    }
    if sel == 0x7fefbbe0 { // assertLeDecimal(uint256,uint256,uint256,string)
        return 60203;
    }
    if sel == 0x11d1364a { // assertLeDecimal(int256,int256,uint256)
        return 60302;
    }
    if sel == 0xaa5cf788 { // assertLeDecimal(int256,int256,uint256,string)
        return 60303;
    }
    if sel == 0x16d207c6 { // assertApproxEqAbs(uint256,uint256,uint256)
        return 90200;
    }
    if sel == 0xf710b062 { // assertApproxEqAbs(uint256,uint256,uint256,string)
        return 90201;
    }
    if sel == 0x240f839d { // assertApproxEqAbs(int256,int256,uint256)
        return 90300;
    }
    if sel == 0x8289e621 { // assertApproxEqAbs(int256,int256,uint256,string)
        return 90301;
    }
    if sel == 0x8cf25ef4 { // assertApproxEqRel(uint256,uint256,uint256)
        return 100200;
    }
    if sel == 0x1ecb7d33 { // assertApproxEqRel(uint256,uint256,uint256,string)
        return 100201;
    }
    if sel == 0xfea2d14f { // assertApproxEqRel(int256,int256,uint256)
        return 100300;
    }
    if sel == 0xef277d72 { // assertApproxEqRel(int256,int256,uint256,string)
        return 100301;
    }
    if sel == 0x045c55ce { // assertApproxEqAbsDecimal(uint256,uint256,uint256,uint256)
        return 90202;
    }
    if sel == 0x60429eb2 { // assertApproxEqAbsDecimal(uint256,uint256,uint256,uint256,string)
        return 90203;
    }
    if sel == 0x3d5bc8bc { // assertApproxEqAbsDecimal(int256,int256,uint256,uint256)
        return 90302;
    }
    if sel == 0x6a5066d4 { // assertApproxEqAbsDecimal(int256,int256,uint256,uint256,string)
        return 90303;
    }
    if sel == 0x21ed2977 { // assertApproxEqRelDecimal(uint256,uint256,uint256,uint256)
        return 100202;
    }
    if sel == 0x82d6c8fd { // assertApproxEqRelDecimal(uint256,uint256,uint256,uint256,string)
        return 100203;
    }
    if sel == 0xabbf21cc { // assertApproxEqRelDecimal(int256,int256,uint256,uint256)
        return 100302;
    }
    if sel == 0xfccc11c4 { // assertApproxEqRelDecimal(int256,int256,uint256,uint256,string)
        return 100303;
    }
    if sel == 0x56ca623e { // toString(address)
        return 200400;
    }
    if sel == 0x71aad10d { // toString(bytes)
        return 200700;
    }
    if sel == 0xb11a19e8 { // toString(bytes32)
        return 200500;
    }
    if sel == 0x71dce7da { // toString(bool)
        return 200100;
    }
    if sel == 0x6900a3ae { // toString(uint256)
        return 200200;
    }
    if sel == 0xa322c40e { // toString(int256)
        return 200300;
    }
    if sel == 0x4c63e562 { // assume(bool)
        return 210000;
    }
    if sel == 0x796b89b9 { // getBlockTimestamp()
        return 220000;
    }
    if sel == 0x42cbb15c { // getBlockNumber()
        return 230000;
    }
    if sel == 0xd1a5b36f { // pauseGasMetering()
        return 240000;
    }
    if sel == 0x2bcd50e0 { // resumeGasMetering()
        return 240000;
    }
    if sel == 0x74637a7a { // computeCreateAddress(address,uint256)
        return 250000;
    }
    if sel == 0xd323826a { // computeCreate2Address(bytes32,bytes32,address)
        return 260000;
    }
    if sel == 0x890c283b { // computeCreate2Address(bytes32,bytes32)
        return 270000;
    }
    // END GENERATED TABLE
    0
}
