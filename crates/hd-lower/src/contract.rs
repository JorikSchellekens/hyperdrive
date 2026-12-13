//! Assemble lowered Yul objects into a Starknet contract module, and
//! whole Cairo projects (runtime + contracts + optional test harness).

use std::collections::BTreeMap;
use std::fmt::Write;

use anyhow::{Context, Result};
use hd_yul::Object;

use crate::lower::{lower_object, lower_object_with};
use crate::slots::Mode;
use crate::split::{self, Plan};

/// One Solidity contract lowered to a Cairo module.
#[derive(Clone)]
pub struct Lowered {
    /// Solidity contract name.
    pub name: String,
    /// Cairo module file name (without `.cairo`).
    pub module: String,
    pub source: String,
    /// Constructor entry and type definitions for the class's Starknet ABI
    /// (typed::patch_abi); empty for classes that keep the compiler's ABI.
    pub ctor_abi: Vec<serde_json::Value>,
    /// Typed entry points: (Cairo name, Solidity signature).
    pub entries: Vec<(String, String)>,
    /// Functions without a typed entry point: (signature, reason).
    pub skipped: Vec<(String, String)>,
}

/// Cairo identifier for a Solidity contract name.
fn contract_ident(name: &str) -> String {
    name.replace('$', "_S")
}

pub fn module_name(name: &str) -> String {
    let mut s = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                s.push('_');
            }
            s.push(c.to_ascii_lowercase());
        } else if c == '$' {
            s.push_str("_s");
        } else {
            s.push(c);
        }
    }
    format!("c_{s}")
}

/// The contracts whose creation code `creation` embeds (`new C`,
/// `type(C).creationCode`), sorted.
pub fn children(creation: &Object) -> Vec<String> {
    let runtime = creation.runtime();
    let mut kids: Vec<String> = creation
        .objects
        .iter()
        .chain(runtime.into_iter().flat_map(|r| r.objects.iter()))
        .filter_map(|o| crate::lower::child_name(&o.name))
        .collect();
    kids.sort();
    kids.dedup();
    kids
}

/// Lower a solc creation object (with its nested runtime object).
/// Lower contract `name`. `bytecode` gives the EVM creation code of every
/// contract it may create (`new Child`): it is embedded, so init code and
/// `type(Child).creationCode` match the EVM.
/// The storage slot hashing pass (crate::slots) runs first.
pub fn lower_contract(name: &str, creation: &Object, bytecode: &BTreeMap<String, Vec<u8>>) -> Result<Lowered> {
    let a = crate::slots::analyze(creation);
    lower_contract_split(name, &crate::slots::rewrite(creation, &a), bytecode, &Plan::default(), a.mode)
}

/// `lower_contract`, split into several classes as `plan` says (crate::split).
/// `creation` has been through the slot hashing pass already, which gave
/// `mode` (recorded in the storage's slot-mode marker, see rt::env).
pub fn lower_contract_split(name: &str, creation: &Object, bytecode: &BTreeMap<String, Vec<u8>>, plan: &Plan, mode: Mode) -> Result<Lowered> {
    lower_contract_typed(name, creation, bytecode, plan, mode, None)
}

/// `lower_contract_split`, with typed Starknet entry points generated from
/// solc's JSON ABI (crate::typed), or only the EVM-style entry points when
/// `abi` is None. `abi` is (solc's ABI, the class hash of the shared codec
/// class HdAbi as this hyperdrive build compiles it, the address mode):
/// the typed entry points with dynamic types library-call HdAbi at that
/// hash.
pub fn lower_contract_typed(
    name: &str,
    creation: &Object,
    bytecode: &BTreeMap<String, Vec<u8>>,
    plan: &Plan,
    mode: Mode,
    abi: Option<(&serde_json::Value, &str, u8)>,
) -> Result<Lowered> {
    let runtime = creation.runtime().with_context(|| format!("`{}` has no runtime object", creation.name))?;
    let kids = children(creation);
    let mut children = String::from(
        "/// EVM creation code of the contracts this one creates (rt::create).\npub mod children {\n    use super::super::rt;\n\n    pub fn code(name: felt252) -> rt::Bytes {\n",
    );
    for k in &kids {
        let code = bytecode.get(k).with_context(|| format!("{name} creates {k}, but its EVM bytecode is unavailable"))?;
        let chunks: Vec<String> = code
            .chunks(16)
            .map(|c| {
                let mut b = [0u8; 16];
                b[..c.len()].copy_from_slice(c);
                format!("{:#x}", u128::from_be_bytes(b))
            })
            .collect();
        let _ = writeln!(
            children,
            "        if name == selector!(\"{k}\") {{\n            return rt::Bytes {{ chunks: array![{}].span(), len: {} }};\n        }}",
            chunks.join(", "),
            code.len()
        );
    }
    children.push_str("        core::panics::panic(array!['hd: unknown child', name])\n    }\n}\n\n");
    let nested = creation.objects.iter().filter(|o| crate::lower::child_name(&o.name).is_some()).cloned().collect();
    let creation_code = lower_object(&Object { objects: nested, ..creation.clone() })
        .with_context(|| format!("lowering constructor of {name}"))?;
    // Only selectors the dispatcher has: a plan from an older build of
    // changed source must not send a call to a class without its case.
    let known: Vec<_> = split::cases(runtime).map(|(c, _)| c.into_iter().map(|(s, _)| s).collect()).unwrap_or_default();
    let parts: Vec<Vec<_>> = plan.parts.iter().map(|p| p.iter().copied().filter(|s| known.contains(s)).collect::<Vec<_>>()).collect();
    if plan.ctor_part != 0 && parts.iter().any(|p| p.is_empty()) {
        // Part numbers would shift under the constructor: a plan for other source.
        anyhow::bail!("the split plan of {name} names a part with no selector of this contract's dispatcher; delete split.json and build again");
    }
    let plan = &Plan { parts: parts.into_iter().filter(|p| !p.is_empty()).collect(), ..plan.clone() };
    anyhow::ensure!(plan.ctor_part <= plan.parts.len(), "the split plan of {name} puts the constructor in a part it does not have");
    // The router takes the first part that lists a selector, the parts keep
    // the last: they agree when no selector is in two parts (Lean
    // `SplitProof.routes_eq_route`, `Plan.WF`).
    let mut listed = std::collections::BTreeSet::new();
    anyhow::ensure!(
        plan.parts.iter().flatten().all(|s| listed.insert(*s)),
        "the split plan of {name} puts a selector in two parts; delete split.json and build again"
    );
    let routes = split::routes(plan);
    let main_runtime = if routes.is_empty() { runtime.clone() } else { split::prune(runtime, &|s| s.is_none_or(|s| !routes.contains_key(&s))) };
    // Outlined functions (crate::outline) are stubs in the parts, which hold
    // the functions too large for a class; the main class keeps their bodies.
    let stubs = crate::outline::stubs(&plan.outline);
    let runtime_code = lower_object(&main_runtime).with_context(|| format!("lowering {name}"))?;
    let mut part_code = Vec::new();
    for i in 1..=plan.parts.len() {
        let o = split::prune(runtime, &|s| s.is_some_and(|s| routes.get(&s) == Some(&i)));
        part_code.push(lower_object_with(&o, &stubs, &[]).with_context(|| format!("lowering part {i} of {name}"))?);
    }
    let mut outline_code = Vec::new();
    for (k, fns) in plan.outline.iter().enumerate() {
        let o = crate::outline::object(runtime, fns)?;
        // What it calls in other outline classes is a stub here too.
        let others: BTreeMap<String, (usize, usize)> = stubs.iter().filter(|(f, _)| !fns.contains(f)).map(|(f, v)| (f.clone(), *v)).collect();
        outline_code.push(lower_object_with(&o, &others, fns).with_context(|| format!("lowering outline class {} of {name}", k + 1))?);
    }
    let ident = contract_ident(name);
    let solname = name;
    let module = module_name(name);
    let typed = match abi {
        Some((a, _, addr)) => Some(crate::typed::generate(a, &format!("hd_out::{module}::{ident}"), addr).with_context(|| format!("typed ABI of {name}"))?),
        None => None,
    };

    let mut src = String::new();
    let _ = writeln!(src, "//! {name}: generated by hyperdrive from solc's Yul. Do not edit.\n");
    src.push_str("/// Constructor: solc's creation object.\npub mod creation {\n");
    src.push_str(&indent(&creation_code));
    src.push_str("}\n\n/// Deployed code: solc's runtime object.\npub mod runtime {\n");
    src.push_str(&indent(&runtime_code));
    src.push_str("}\n\n");
    for (i, code) in part_code.iter().enumerate() {
        let _ = writeln!(src, "/// Part {} of the runtime object (class split, see `split.json`): only its selectors' cases.\npub mod runtime_p{} {{", i + 1, i + 1);
        src.push_str(&indent(code));
        src.push_str("}\n\n");
    }
    for (k, code) in outline_code.iter().enumerate() {
        let _ = writeln!(src, "/// Outline class {} of the runtime object (crate::outline, `split.json`): its functions, run by library call.\npub mod runtime_o{} {{", k + 1, k + 1);
        src.push_str(&indent(code));
        src.push_str("}\n\n");
    }
    src.push_str(&children);
    src.push_str(&split_classes(&ident, plan));
    let ctor_body = if plan.ctor {
        format!("        rt::entry::run_ctor_part(part_class({}), args, value);\n", plan.ctor_index())
    } else {
        "        let mut ctx = rt::ctx::new(rt::bytes::empty(), rt::bytes::from_felts(args), false);\n        rt::ctx::set_value(ref ctx, value);\n        rt::entry::finish_constructor(super::creation::main(ref ctx));\n".to_string()
    };
    // Slot-mode marker (rt::env::slot_mode_*): code that hashes slots records
    // its mode in its own storage at construction and checks it in every
    // delegatecall frame, so code of different modes never shares storage.
    let (mode_init, mode_check) = match mode {
        Mode::Neutral => (String::new(), String::new()),
        m => (
            format!("        rt::env::slot_mode_init({});\n", m.marker()),
            format!("        rt::env::slot_mode_check({});\n", m.marker()),
        ),
    };
    let routed = !routes.is_empty();
    let route_exec = if routed {
        "        let part = route(calldata);\n        if part != 0 {\n            return rt::entry::run_part(part, calldata, value, is_static, code_owner);\n        }\n".to_string()
    } else {
        String::new()
    };
    let router = router(&ident, plan);
    let (uses, structs, ctor_doc, ctor_typed, typed_fns, run_fn) = match (&typed, abi) {
        (Some(t), Some((_, abi_class, _))) => (
            String::new(),
            String::new(),
            "`[registry, arguments...]` with the typed arguments of the Starknet ABI".to_string(),
            t.ctor.clone(),
            t.functions.iter().map(|f| f.external.as_str()).collect::<String>(),
            typed_glue(abi_class, t.functions.iter().any(|f| f.fast)),
        ),
        _ => (
            String::new(),
            String::new(),
            "the legacy `[registry, len, chunks..., deferred]`".to_string(),
            "                let registry: felt252 = rt::abi::take(ref __d);\n                let args: Span<felt252> = rt::abi::take(ref __d);\n                let deferred: bool = rt::abi::take(ref __d);\n                if deferred {\n                    rt::alias::defer(registry, starknet::get_caller_address().into());\n                } else {\n                    run_constructor(registry, args);\n                }\n".to_string(),
            String::new(),
            String::new(),
        ),
    };
    let ctor_abi = match &typed {
        Some(t) => {
            let mut v = t.ctor_abi.clone();
            // The entry points take raw felts: their typed ABI entries.
            for f in &t.functions {
                v.extend(f.abi.iter().cloned());
            }
            v
        }
        None => crate::typed::legacy_ctor_abi(),
    };
    let _ = write!(
        src,
        r#"#[starknet::contract]
pub mod {ident} {{
    use super::super::rt;
{uses}
    #[storage]
    struct Storage {{}}

{structs}    /// Runs the Solidity constructor. `registry` is the HdRegistry that
    /// assigns this contract's 160-bit alias (0 for none). `args` are the
    /// ABI-encoded constructor arguments as `[len, 16-byte chunks...]`.
    /// `deferred` (set by `create` in another hyperdrive contract) only
    /// records the deployer: the Solidity constructor then runs in
    /// `__hd_init`, an ordinary call whose failure Starknet rolls back and
    /// reports to the creator, as a failed CREATE on the EVM. A constructor
    /// panic inside deploy_syscall would instead abort the transaction.
    ///
    /// The calldata is read by rt::abi::ctor_data: `[-1, registry, args...]`
    /// (ABI-encoded arguments), `[-2, registry]` (deferred), or else
    /// {ctor_doc}.
    #[constructor]
    fn constructor(ref self: ContractState, data: rt::abi::Rest) {{
        match rt::abi::ctor_data(data) {{
            rt::abi::CtorData::Raw((registry, args)) => run_constructor(registry, args),
            rt::abi::CtorData::Deferred(registry) => rt::alias::defer(registry, starknet::get_caller_address().into()),
            rt::abi::CtorData::Typed(d) => {{
                let mut __d = d;
{ctor_typed}            }},
        }}
    }}

    fn run_constructor(registry: felt252, args: Span<felt252>) {{
        let value = rt::alias::init(registry, rt::alias::deployer(starknet::get_caller_address().into()));
        start_constructor(value, args);
    }}

    fn start_constructor(value: u256, args: Span<felt252>) {{
{mode_init}{ctor_body}    }}
{router}
{run_fn}{typed_fns}
    /// Second phase of a deferred deployment: runs the Solidity
    /// constructor. Only the deployer may call it, once.
    #[external(v0)]
    fn __hd_init(ref self: ContractState, args: Span<felt252>) {{
        let registry = rt::alias::take_deferred(starknet::get_caller_address().into());
        run_constructor(registry, args);
    }}

    /// Runs `calldata` through solc's dispatcher, in a frame with call
    /// value `value`, static with `is_static`, and running for the storage of
    /// `code_owner` if it is not 0 (delegatecall): the `__evm_*` entry
    /// points and the typed entry points with static signatures (`__hd_fast`).
    #[inline(never)]
    fn __hd_exec(calldata: Span<felt252>, value: u256, is_static: bool, code_owner: felt252) -> Span<felt252> {{
{route_exec}        let mut ctx = rt::ctx::new(rt::bytes::from_felts(calldata), rt::bytes::empty(), is_static);
        if value != 0 {{
            rt::ctx::set_value(ref ctx, value);
        }}
        if code_owner != 0 {{
            rt::ctx::set_code_owner(ref ctx, code_owner);
        }}
        rt::entry::finish_call(super::runtime::main(ref ctx))
    }}

    /// Executes an EVM call: `calldata` and the result are `[len, 16-byte chunks...]`.
    #[external(v0)]
    fn __evm_call(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {{
        __hd_exec(calldata, 0, false, 0)
    }}

    /// Executes an EVM call carrying `value` of the value token, which the
    /// caller approved to this contract beforehand.
    #[external(v0)]
    fn __evm_call_value(ref self: ContractState, calldata: Span<felt252>, value: u256) -> Span<felt252> {{
        rt::value::receive(value);
        __hd_exec(calldata, value, false, 0)
    }}

    /// Runs this class's code for another contract's `delegatecall`, on that
    /// contract's storage (library call). Refused unless armed by it.
    #[external(v0)]
    fn __evm_delegatecall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {{
        let (value, is_static, code_owner) = rt::call::delegate_entry();
{mode_check}        __hd_exec(calldata, value, is_static, code_owner)
    }}

    /// This contract's immutable `name` (for delegatecall frames running
    /// this contract's code elsewhere).
    #[external(v0)]
    fn __hd_immutable(self: @ContractState, name: felt252) -> u256 {{
        rt::env::own_immutable(name)
    }}

    /// Executes an EVM staticcall: like `__evm_call`, but state changes halt.
    #[external(v0)]
    fn __evm_staticcall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {{
        __hd_exec(calldata, 0, true, 0)
    }}

    /// The selector of this contract's Solidity name (what `new` looks up).
    #[external(v0)]
    fn __hd_name(self: @ContractState) -> felt252 {{
        selector!("{solname}")
    }}

    /// This contract's 160-bit EVM address.
    #[external(v0)]
    fn __hd_alias(self: @ContractState) -> u256 {{
        rt::alias::self_alias()
    }}

    /// Reads an EVM storage slot through hyperdrive's storage mapping. Only
    /// in the local runner's build (it compares slots with revm).
    #[cfg(test)]
    #[external(v0)]
    fn __hd_sload(self: @ContractState, slot: u256) -> u256 {{
        rt::env::sload(slot)
    }}
}}
"#
    );
    let (entries, skipped) = match typed {
        Some(t) => (t.entries, t.skipped.into_iter().map(|k| (k.signature, k.reason)).collect()),
        None => (Vec::new(), Vec::new()),
    };
    Ok(Lowered { name: name.to_string(), module, source: src, ctor_abi, entries, skipped })
}

/// The typed entry points' shared code in the contract module: HdAbi's
/// class hash (the codec for dynamic types; Cairo's test class hash on the
/// local runner, which declares the classes of its own build) and, when
/// some entry point has a static signature, `__hd_fast`, which encodes its
/// arguments, runs the call as `__evm_call`/`__evm_staticcall` would and
/// decodes the result, all in this class (rt::abi, "the static fast path").
fn typed_glue(abi_class: &str, fast: bool) -> String {
    let mut s = format!(
        "    /// Class hash of the shared codec class HdAbi, as this hyperdrive build compiles it.\n    #[cfg(not(test))]\n    fn __hd_abi_class() -> felt252 {{\n        {abi_class}\n    }}\n\n    #[cfg(test)]\n    fn __hd_abi_class() -> felt252 {{\n        crate::precompiles::HdAbi::TEST_CLASS_HASH.into()\n    }}\n\n"
    );
    if fast {
        s.push_str(
            "    /// A typed entry point with a static signature: selector and length\n    /// (rt::abi::fast_calldata), static\n    /// descriptors of its parameters and results (rt::abi::fast_calldata), static\n    /// flag (views), raw Serde arguments; the raw Serde result. Runs the call\n    /// as `__evm_call` (`__evm_staticcall` for views) does; a revert panics\n    /// with the same data.\n    #[inline(never)]\n    fn __hd_fast(head: u128, ins: u128, outs: u128, is_static: bool, args: rt::abi::Rest) -> rt::abi::Rest {\n        let r = __hd_exec(rt::abi::fast_calldata(head, ins, args.data), 0, is_static, 0);\n        rt::abi::Rest { data: rt::abi::fast_decode(rt::bytes::from_felts(r), outs) }\n    }\n\n",
        );
    }
    s
}

fn indent(s: &str) -> String {
    s.lines().map(|l| if l.is_empty() { "\n".to_string() } else { format!("    {l}\n") }).collect()
}

/// Block n's hash on the local runner's chains: (n + 1) times this, on both
/// the Starknet side (the harness sets it for get_block_hash_syscall) and
/// revm (hd_evm::test_block_hash), so `diff` compares blockhash results.
pub const TEST_BLOCK_HASH_FACTOR: u128 = 0x9e3779b97f4a7c15f39cc0605cedc835;

/// Test harness contract used by the local runner: deploys contracts and
/// calls them as a given account, with chosen block context.
fn harness(contracts: &[Lowered]) -> String {
    let mut classes = String::new();
    // Registry name and class hash of each precompile class.
    let mut precompiles = String::new();
    for (ident, name, _) in crate::runtime::PRECOMPILE_CLASSES {
        let _ = writeln!(
            precompiles,
            "        out.append('{name}');\n        out.append(crate::precompiles::{ident}::TEST_CLASS_HASH.into());"
        );
    }
    for c in contracts {
        let _ = writeln!(
            classes,
            "        out.append(crate::{}::{}::TEST_CLASS_HASH.into());",
            c.module,
            contract_ident(&c.name)
        );
    }
    // blockhash (HD0153): the runner's chain has block hashes only when a
    // contract reads them, so other runs pay no steps for them.
    let hashes = if contracts.iter().any(|c| c.source.contains("rt::env::blockhash(") || c.source.contains("rt::env::prevrandao(")) {
        format!(
            "        let mut n = if number > 256 {{ number - 256 }} else {{ 0 }};\n        while n + crate::rt::env::BLOCKHASH_LAG <= number {{\n            let nf: felt252 = n.into();\n            let h = (nf + 1) * {:#x};\n            testing::set_block_hash(n, h);\n            n += 1;\n        }}\n",
            TEST_BLOCK_HASH_FACTOR
        )
    } else {
        String::new()
    };
    format!(
        r#"//! Local execution harness (not deployed).

#[starknet::contract]
pub mod Harness {{
    use starknet::syscalls::{{call_contract_syscall, deploy_syscall}};
    use starknet::testing;

    #[storage]
    struct Storage {{}}

    /// Class hashes of the compiled contracts, in build order.
    #[external(v0)]
    fn classes(self: @ContractState) -> Span<felt252> {{
        let mut out = array![];
{classes}        out.span()
    }}

    #[external(v0)]
    fn registry_class(self: @ContractState) -> Span<felt252> {{
        let mut out = array![crate::registry::HdRegistry::TEST_CLASS_HASH.into(), crate::value_token::HdValue::TEST_CLASS_HASH.into()];
{precompiles}        out.span()
    }}

    /// Deploy `class_hash` as `deployer`. Returns `[0, address]` or `[1, panic data...]`.
    #[external(v0)]
    fn deploy(
        ref self: ContractState, class_hash: felt252, salt: felt252, deployer: felt252,
        timestamp: u64, number: u64, tx_hash: felt252, args: Span<felt252>,
    ) -> Span<felt252> {{
        testing::set_transaction_hash(tx_hash);
        testing::set_contract_address(deployer.try_into().unwrap());
        testing::set_account_contract_address(deployer.try_into().unwrap());
        testing::set_block_timestamp(timestamp);
        testing::set_block_number(number);
{hashes}        testing::set_chain_id('SN_LOCAL');
        match deploy_syscall(class_hash.try_into().unwrap(), salt, args, false) {{
            Ok((addr, _)) => array![0, addr.into()].span(),
            Err(data) => {{
                let mut r = array![1];
                r.append_span(data.span());
                r.span()
            }},
        }}
    }}

    /// A test account at `at`: the harness class is placed there (a
    /// Starknet account is a deployed contract). Returns `[0]` or `[1, panic data...]`.
    #[external(v0)]
    fn place_account(ref self: ContractState, at: felt252) -> Span<felt252> {{
        let me = starknet::get_contract_address();
        testing::set_contract_address(at.try_into().unwrap());
        let r = starknet::syscalls::replace_class_syscall(TEST_CLASS_HASH.try_into().unwrap());
        testing::set_contract_address(me);
        match r {{
            Ok(()) => array![0].span(),
            Err(data) => {{
                let mut r = array![1];
                r.append_span(data.span());
                r.span()
            }},
        }}
    }}

    /// Call `selector` on `to` as `caller`. Returns `[0, result...]` or `[1, panic data...]`.
    #[external(v0)]
    fn call(
        ref self: ContractState, caller: felt252, to: felt252, selector: felt252,
        timestamp: u64, number: u64, tx_hash: felt252, calldata: Span<felt252>,
    ) -> Span<felt252> {{
        testing::set_contract_address(caller.try_into().unwrap());
        testing::set_account_contract_address(caller.try_into().unwrap());
        testing::set_block_timestamp(timestamp);
        testing::set_block_number(number);
{hashes}        testing::set_chain_id('SN_LOCAL');
        testing::set_transaction_hash(tx_hash);
        match call_contract_syscall(to.try_into().unwrap(), selector, calldata) {{
            Ok(ret) => {{
                let mut r = array![0];
                r.append_span(ret);
                r.span()
            }},
            Err(data) => {{
                let mut r = array![1];
                r.append_span(data.span());
                r.span()
            }},
        }}
    }}

    /// Revert locations (`run`, `diff`): take on the context `call` gives
    /// `to` (caller, address, block, tx), so the runner can then execute
    /// `to`'s entry point as the top frame and trace it.
    #[external(v0)]
    fn enter(ref self: ContractState, caller: felt252, to: felt252, timestamp: u64, number: u64, tx_hash: felt252) {{
        testing::set_caller_address(caller.try_into().unwrap());
        testing::set_contract_address(to.try_into().unwrap());
        testing::set_account_contract_address(caller.try_into().unwrap());
        testing::set_block_timestamp(timestamp);
        testing::set_block_number(number);
{hashes}        testing::set_chain_id('SN_LOCAL');
        testing::set_transaction_hash(tx_hash);
    }}

    /// Next event emitted by `addr`: `[n_keys, keys..., n_data, data...]`, or empty.
    #[external(v0)]
    fn pop_log(ref self: ContractState, addr: felt252) -> Span<felt252> {{
        match testing::pop_log_raw(addr.try_into().unwrap()) {{
            Some((keys, data)) => {{
                let mut r = array![keys.len().into()];
                r.append_span(keys);
                r.append(data.len().into());
                r.append_span(data);
                r.span()
            }},
            None => array![].span(),
        }}
    }}
}}
"#
    )
}

/// All files of a Cairo crate holding the runtime and `contracts`.
/// With `trace`, `rt::ctx::slot_hash` emits each slot's preimage as an
/// `hd.slot_trace` event, so the local runner can map EVM slot numbers to
/// Poseidon slots (`hyperdrive diff`/`test` only; never in deployed classes,
/// and off in `bench`, whose costs it would distort). `addr_mode` is the
/// address mode of hyperdrive.toml's `[addresses]` (see [`addr_mode`]);
/// `proved_g2` its `[precompiles] proved_g2` (see [`precompile_mode`]).
pub fn project_files(contracts: &[Lowered], with_harness: bool, trace: bool, addr_mode: u8, proved_g2: bool) -> Vec<(String, String)> {
    project_files_linked(contracts, with_harness, trace, addr_mode, proved_g2, &[])
}

/// [`project_files`] for code that links external libraries (`libs`, see
/// [`libs_module`]).
pub fn project_files_linked(
    contracts: &[Lowered],
    with_harness: bool,
    trace: bool,
    addr_mode: u8,
    proved_g2: bool,
    libs: &[LinkedLib],
) -> Vec<(String, String)> {
    project_files_stored(contracts, with_harness, trace, addr_mode, proved_g2, libs, &[])
}

/// [`project_files_linked`] with the creation codes rt::create::stored_of
/// matches (`stored`, see [`StoredCode`]).
pub fn project_files_stored(
    contracts: &[Lowered],
    with_harness: bool,
    trace: bool,
    addr_mode: u8,
    proved_g2: bool,
    libs: &[LinkedLib],
    stored: &[StoredCode],
) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> =
        crate::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    let mut lib = String::from("//! Generated by hyperdrive.\n\npub mod rt;\npub mod registry;\npub mod value_token;\npub mod precompiles;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\n");
    files.push(("slot_trace.cairo".into(), slot_trace(trace)));
    files.push(("addr_mode.cairo".into(), self::addr_mode(addr_mode)));
    files.push(("precompile_mode.cairo".into(), precompile_mode(proved_g2)));
    files.push(("libs.cairo".into(), libs_module_with(libs, stored)));
    for c in contracts {
        let _ = writeln!(lib, "pub mod {};", c.module);
        files.push((format!("{}.cairo", c.module), c.source.clone()));
    }
    if with_harness {
        lib.push_str("#[cfg(target: 'test')]\npub mod harness;\n");
        files.push(("harness.cairo".into(), harness(contracts)));
    }
    files.push(("lib.cairo".into(), lib));
    files
}

/// A linked external library, as the code that calls it sees it.
#[derive(Debug, Clone)]
pub struct LinkedLib {
    /// The address `linkersymbol("file:Lib")` stands for (crate::link).
    pub alias: [u8; 20],
    /// Its class hash as declared (hex).
    pub class_hash: String,
    /// Cairo path of its contract module when the same crate holds it (the
    /// local runner, whose class hashes are Cairo's test class hashes).
    pub test_path: Option<String>,
}

/// An EVM creation code that may reach `create`/`create2` as raw init code
/// (rt::create::stored_of): a contract this build embeds (`new`,
/// `type(C).creationCode`) or names in hyperdrive.toml `[create] stored`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCode {
    /// Solidity contract name: its class is the one declared under
    /// selector(name), as for `new`.
    pub name: String,
    /// Its EVM creation code (without constructor arguments).
    pub code: Vec<u8>,
}

/// The generated `libs` module: `class_of(a)`, the class hash of the
/// linked library whose alias is `a`, else 0. rt::call::delegatecall runs
/// that class by library call; rt::env::extcodesize counts it as code.
pub fn libs_module(libs: &[LinkedLib]) -> String {
    libs_module_with(libs, &[])
}

/// `stored_codes()` of the `libs` module: (selector of the contract name,
/// length L, the 32-byte word ending at L, keccak256 of the code) for each
/// creation code of at least 32 bytes, in `stored`'s order
/// (rt::create::stored_of).
fn stored_fn(stored: &[StoredCode]) -> String {
    let word = |b: &[u8]| format!("0x{}", alloy_primitives::hex::encode(b));
    let mut rows = Vec::new();
    for c in stored.iter().filter(|c| c.code.len() >= 32) {
        let n = c.code.len();
        let h = alloy_primitives::keccak256(&c.code);
        rows.push(format!("        (selector!(\"{}\"), {n}_u32, {}_u256, {}_u256),", c.name, word(&c.code[n - 32..]), word(h.as_slice())));
    }
    format!(
        "\n/// EVM creation codes this build may receive as raw init code\n/// (rt::create::stored_of): (selector of the contract name, length, the\n/// 32-byte word ending at the length, keccak256 of the code).\npub fn stored_codes() -> Span<(felt252, u32, u256, u256)> {{\n    array![\n{}\n    ].span()\n}}\n",
        rows.join("\n")
    )
}

/// [`libs_module`] with the creation codes rt::create::stored_of matches.
pub fn libs_module_with(libs: &[LinkedLib], stored: &[StoredCode]) -> String {
    let mut s = String::from(
        "//! Linked external libraries of this build (hyperdrive `link`): the class\n//! each library alias stands for. rt::call::delegatecall runs it by library\n//! call, so a library needs no instance. Also the EVM creation codes this\n//! build knows (`stored_codes`).\n\n",
    );
    s.push_str(&stored_fn(stored));
    if libs.is_empty() {
        s.push_str("\n#[inline(always)]\npub fn class_of(a: u256) -> felt252 {\n    let _ = a;\n    0\n}\n");
        return s;
    }
    let word = |a: &[u8; 20]| {
        let mut w = [0u8; 32];
        w[12..].copy_from_slice(a);
        format!("0x{}", w.iter().map(|b| format!("{b:02x}")).collect::<String>().trim_start_matches('0'))
    };
    let mut deployed = String::new();
    let mut test = String::new();
    for l in libs {
        let a = word(&l.alias);
        let _ = writeln!(deployed, "    if a == {a} {{\n        return {};\n    }}", l.class_hash);
        let t = match &l.test_path {
            Some(p) => format!("{p}::TEST_CLASS_HASH.into()"),
            None => l.class_hash.clone(),
        };
        let _ = writeln!(test, "    if a == {a} {{\n        return {t};\n    }}");
    }
    let _ = write!(
        s,
        "#[cfg(not(test))]\npub fn class_of(a: u256) -> felt252 {{\n{deployed}    0\n}}\n\n#[cfg(test)]\npub fn class_of(a: u256) -> felt252 {{\n{test}    0\n}}\n"
    );
    s
}

/// The generated `addr_mode` module: the address mode of this build as
/// constants, so rt::alias keeps only the code of that mode. Bit 0 of
/// `mode`: accounts are their low 160 bits (claims ignored); bit 1:
/// contracts are the low 160 bits of their Starknet address
/// (hd_check::config::Addresses::mode).
pub fn addr_mode(mode: u8) -> String {
    format!(
        "//! Address mode of this build (hyperdrive.toml `[addresses]`, rt::alias).\n\npub const MODE: u8 = {mode};\n/// `ethereum_accounts = true`: claimed Ethereum addresses are honoured.\npub const ETHEREUM_ACCOUNTS: bool = {};\n/// `contract_aliases = \"starknet\"`: a contract is the low 160 bits of its Starknet address.\npub const STARKNET_ALIASES: bool = {};\n",
        mode & 1 == 0,
        mode & 2 != 0
    )
}

/// The generated `precompile_mode` module: hyperdrive.toml's
/// `[precompiles] proved_g2`. When true, rt::precompile::call adds
/// rt::precompile::PROVED to the address it passes to the shared precompile
/// classes, which then run the proved subgroup checks and cofactor clearing.
pub fn precompile_mode(proved_g2: bool) -> String {
    format!(
        "//! Precompile mode of this build (hyperdrive.toml `[precompiles]`, rt::precompile).\n\n/// `proved_g2 = true`: subgroup checks by [r]q = O and MAP_FP2_TO_G2 by [h_eff].\npub const PROVED_G2: bool = {proved_g2};\n"
    )
}

/// The generated `slot_trace` module (`rt::ctx::slot_hash` calls
/// `crate::slot_trace::record`): an event in test builds, a no-op otherwise.
pub fn slot_trace(on: bool) -> String {
    if on {
        r#"//! Slot hash trace: a test build of the local runner (`hyperdrive diff` and
//! `test`). Each Poseidon slot is emitted with its preimage, so the runner can
//! compare it with the EVM's keccak256 slot. Never part of a deployed class.

pub const ON: bool = true;

pub fn record(slot: u256, data: @crate::rt::Bytes) {
    let mut d: Array<felt252> = array![slot.high.into(), slot.low.into()];
    d.append_span(crate::rt::bytes::to_felts(data).span());
    starknet::SyscallResultTrait::unwrap_syscall(
        starknet::syscalls::emit_event_syscall(array!['hd.slot_trace'].span(), d.span()),
    );
}
"#
        .into()
    } else {
        "//! Slot hash trace: off in this build (see `hyperdrive diff`).\n\npub const ON: bool = false;\n\n#[inline(always)]\npub fn record(_slot: u256, _data: @crate::rt::Bytes) {}\n".into()
    }
}

/// The class-split glue of the main contract: `part_class` (deployed class
/// hashes from the plan; Cairo's test class hashes on the local runner) and
/// `route` (the part serving a call's selector, 0 for this class).
fn router(ident: &str, plan: &Plan) -> String {
    if !plan.is_split() {
        return String::new();
    }
    let names = plan.class_names(ident);
    let mut test = String::new();
    let mut deployed = String::new();
    for (i, n) in names.iter().enumerate() {
        let h = plan.hashes.get(i).cloned().unwrap_or_else(|| "0".into());
        let _ = writeln!(test, "        if i == {i} {{\n            return super::{n}::TEST_CLASS_HASH.into();\n        }}");
        let _ = writeln!(deployed, "        if i == {i} {{\n            return {h};\n        }}");
    }
    let mut out = format!(
        "\n    /// Class hash of split class `i` ({}).\n    #[cfg(test)]\n    fn part_class(i: u32) -> felt252 {{\n{test}        0\n    }}\n\n    #[cfg(not(test))]\n    fn part_class(i: u32) -> felt252 {{\n{deployed}        0\n    }}\n",
        names.join(", ")
    );
    if !plan.parts.is_empty() {
        let mut arms = String::new();
        for (i, p) in plan.parts.iter().enumerate() {
            let cond: Vec<String> = p.iter().map(|s| format!("sel == {s:#x}")).collect();
            let _ = writeln!(arms, "        if {} {{\n            return part_class({});\n        }}", cond.join(" || "), plan.part_index(i + 1));
        }
        let _ = write!(
            out,
            "\n    /// The split class serving this call: its dispatcher value `shr(224, calldataload(0))`\n    /// selects the case, so the class holding that case runs the call. 0: this class.\n    fn route(calldata: Span<felt252>) -> felt252 {{\n        let sel: u32 = rt::entry::dispatch_value(calldata);\n{arms}        0\n    }}\n"
        );
    }
    out
}

/// The part classes of a split contract: the constructor and each runtime part.
fn split_classes(ident: &str, plan: &Plan) -> String {
    let mut out = String::new();
    // The constructor's entry point, in its own class or in a part class.
    let ctor_entry = r#"
    /// Runs the Solidity constructor (class split): by library call from the
    /// main class's constructor, once.
    #[external(v0)]
    fn __hd_ctor(ref self: ContractState, args: Span<felt252>, value: u256) {
        let mut ctx = rt::ctx::new(rt::bytes::empty(), rt::bytes::from_felts(args), false);
        rt::ctx::set_value(ref ctx, value);
        rt::entry::finish_constructor(super::creation::main(ref ctx));
    }
"#;
    if plan.ctor_class() {
        let _ = write!(
            out,
            r#"/// {ident}'s constructor as its own class (class split). Run once, by
/// library call from {ident}'s constructor; never deployed.
#[starknet::contract]
pub mod {ident}_Ctor {{
    use super::super::rt;

    #[storage]
    struct Storage {{}}
{ctor_entry}}}

"#
        );
    }
    for i in 1..=plan.parts.len() {
        let ctor_entry = if plan.ctor && plan.ctor_part == i { ctor_entry } else { "" };
        let _ = write!(
            out,
            r#"/// Part {i} of {ident}'s runtime (class split): run by library call from
/// {ident}'s entry points for its selectors; never deployed.
#[starknet::contract]
pub mod {ident}_P{i} {{
    use super::super::rt;

    #[storage]
    struct Storage {{}}

    #[external(v0)]
    fn __hd_part(
        ref self: ContractState, calldata: Span<felt252>, value: u256, is_static: bool, code_owner: felt252,
    ) -> Span<felt252> {{
        let mut ctx = rt::ctx::new(rt::bytes::from_felts(calldata), rt::bytes::empty(), is_static);
        rt::ctx::set_value(ref ctx, value);
        rt::ctx::set_code_owner(ref ctx, code_owner);
        rt::entry::finish_call(super::runtime_p{i}::main(ref ctx))
    }}
{ctor_entry}}}

"#
        );
    }
    if !plan.outline.is_empty() {
        let mut test = String::new();
        let mut deployed = String::new();
        for k in 1..=plan.outline.len() {
            let h = plan.hashes.get(plan.outline_index(k)).cloned().unwrap_or_else(|| "0".into());
            let _ = writeln!(test, "    if k == {k} {{\n        return {ident}_O{k}::TEST_CLASS_HASH.into();\n    }}");
            let _ = writeln!(deployed, "    if k == {k} {{\n        return {h};\n    }}");
        }
        let _ = write!(
            out,
            "/// Class hash of outline class `k` (crate::outline).\n#[cfg(test)]\npub fn outline_class(k: u32) -> felt252 {{\n{test}    0\n}}\n\n#[cfg(not(test))]\npub fn outline_class(k: u32) -> felt252 {{\n{deployed}    0\n}}\n\n"
        );
    }
    for k in 1..=plan.outline.len() {
        let _ = write!(
            out,
            r#"/// Outline class {k} of {ident} (crate::outline): runs outlined functions
/// by library call from {ident}'s classes, on their frame; never deployed.
#[starknet::contract]
pub mod {ident}_O{k} {{
    use super::super::rt;

    #[storage]
    struct Storage {{}}

    #[external(v0)]
    fn __hd_outline(ref self: ContractState, data: Span<felt252>) -> Span<felt252> {{
        let (id, args, mut ctx) = rt::outline::enter(data);
        let r = super::runtime_o{k}::outlined(ref ctx, id, args);
        rt::outline::leave(ref ctx, r)
    }}
}}

"#
        );
    }
    out
}

