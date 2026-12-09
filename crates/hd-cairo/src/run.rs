//! Execute compiled contracts locally on the Cairo VM, through the generated
//! `Harness` contract (deploys and calls with chosen caller and block context).

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_runner::{Arg, ProfilingInfoCollectionConfig, RunResultValue, SierraCasmRunner, StarknetState};
use cairo_lang_sierra::program::Function;
use cairo_lang_starknet::contract::ContractInfo;
use starknet_types_core::felt::Felt as Felt252;

use crate::compile::Compiled;

/// EVM-style bytes encoded for hyperdrive entry points: `[len, 16-byte chunks...]`.
pub fn encode_bytes(data: &[u8]) -> Vec<Felt252> {
    let mut out = vec![Felt252::from(data.len() as u64)];
    for chunk in data.chunks(16) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        out.push(Felt252::from(u128::from_be_bytes(buf)));
    }
    out
}

pub fn decode_bytes(felts: &[Felt252]) -> Result<Vec<u8>> {
    let len: usize = felt_u64(felts.first().context("empty byte encoding")?)? as usize;
    let mut out = Vec::with_capacity(len);
    let n = len.div_ceil(16);
    if felts.len() < n + 1 {
        bail!("byte encoding shorter than its length");
    }
    for f in felts[1..=n].iter() {
        let v: u128 = f.to_biguint().try_into().map_err(|_| anyhow!("chunk exceeds 128 bits"))?;
        out.extend_from_slice(&v.to_be_bytes());
    }
    if out.len() < len {
        bail!("byte encoding shorter than its length");
    }
    out.truncate(len);
    Ok(out)
}

fn felt_u64(f: &Felt252) -> Result<u64> {
    f.to_biguint().try_into().map_err(|_| anyhow!("value does not fit u64"))
}

/// How a call ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Returned data (Yul `return`, or `stop`/end of code with no data).
    Success(Vec<u8>),
    /// Yul `revert` with data.
    Revert(Vec<u8>),
    /// Any other failure: `invalid`, out of gas, a runtime panic. Carries
    /// the decoded panic reason.
    Failure(String),
}

/// A Starknet event: keys and data felts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Event {
    pub keys: Vec<Felt252>,
    pub data: Vec<Felt252>,
}

/// A call's outcome plus measured cost.
#[derive(Debug, Clone)]
pub struct CallResult {
    pub outcome: Outcome,
    pub events: Vec<Event>,
    /// Cairo VM steps of the call, including harness overhead.
    pub steps: usize,
    /// AddMod and MulMod builtin instances (circuits, e.g. the bn254
    /// pairing): work not counted in `steps`.
    pub mod_ops: usize,
    /// Everything the call used, nested calls included (for `bench`).
    pub usage: Usage,
}

/// Resources of one harness call: VM steps of the contract code, builtin
/// instances by builtin name, and syscalls by Starknet syscall name. The
/// Starknet OS's own work per syscall is not included (see `bench`).
#[derive(Clone, Debug, Default)]
pub struct Usage {
    pub steps: usize,
    pub mod_ops: usize,
    pub builtins: std::collections::BTreeMap<String, usize>,
    pub syscalls: std::collections::BTreeMap<String, usize>,
}

/// How many of the last contract statements a trace keeps.
const TRACE_TAIL: usize = 256;

/// Where a traced call stopped (see [`Chain::trace_call`]): its last
/// statements in contract code, oldest first, each as its call depth and
/// source frames `(file under src/, 0-based line)`, outermost first.
#[derive(Debug, Clone, Default)]
pub struct Traced {
    pub tail: Vec<(usize, Vec<(String, u32)>)>,
}

/// A local Starknet with hyperdrive's compiled contracts declared.
pub struct Chain {
    runner: SierraCasmRunner,
    /// A second runner with the profiler on, built on first use (`profile`).
    profiler: Option<SierraCasmRunner>,
    compiled_info: (cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig, cairo_lang_utils::ordered_hash_map::OrderedHashMap<Felt252, ContractInfo>),
    program: cairo_lang_sierra::program::Program,
    /// Statement -> contract-module source lines (revert locations).
    locations: crate::compile::Locations,
    /// pc -> statement for traces, built on the first `trace_call`.
    tracer: Option<cairo_lang_runnable_utils::builder::RunnableBuilder>,
    harness: ContractInfo,
    state: StarknetState,
    /// Class hashes of the compiled contracts, in build order.
    pub classes: Vec<Felt252>,
    /// The HdRegistry every deployed contract registers its alias with.
    pub registry: Felt252,
    /// HdValue, the ERC20 standing in for native value (registry `value_token`).
    pub value_token: Felt252,
    pub timestamp: u64,
    pub number: u64,
    tx: u64,
    /// `hd.slot_trace` events (test builds with Poseidon storage slots):
    /// `[slot.high, slot.low, len, chunks...]` of each slot hash's
    /// preimage, with the contract that emitted it (whose storage the slot
    /// is in; a library call emits as the calling contract). Kept out of
    /// the events `drain_events` returns.
    pub slot_trace: Vec<(Felt252, Vec<Felt252>)>,
}

const GAS: usize = 4_000_000_000;

/// A saved chain state (`Chain::snapshot`).
#[derive(Clone)]
pub struct Snapshot {
    state: StarknetState,
    timestamp: u64,
    number: u64,
    tx: u64,
}

/// A big-endian word as the (low, high) halves of a u256.
fn split_word(w: [u8; 32]) -> (Felt252, Felt252) {
    let hi = u128::from_be_bytes(w[..16].try_into().unwrap());
    let lo = u128::from_be_bytes(w[16..].try_into().unwrap());
    (Felt252::from(lo), Felt252::from(hi))
}

/// A 160-bit alias as the (low, high) halves of a u256.
fn split_alias(a: [u8; 20]) -> (Felt252, Felt252) {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(&a);
    let hi = u128::from_be_bytes(w[..16].try_into().unwrap());
    let lo = u128::from_be_bytes(w[16..].try_into().unwrap());
    (Felt252::from(lo), Felt252::from(hi))
}

/// Starknet selector of a name (`selector!` in Cairo).
pub fn selector(name: &str) -> Felt252 {
    Felt252::from(cairo_lang_starknet_classes::keccak::starknet_keccak(name.as_bytes()))
}

impl Chain {
    pub fn new(compiled: Compiled) -> Result<Self> {
        let metadata = compiled.metadata_config();
        let harness = compiled
            .contracts_info
            .values()
            .find(|c| c.externals.contains_key(&selector("classes")) && c.externals.contains_key(&selector("pop_log")))
            .cloned()
            .context("generated project has no harness contract")?;
        let runner = SierraCasmRunner::new(compiled.program.clone(), Some(metadata), compiled.contracts_info.clone(), None)
            .map_err(|e| anyhow!("preparing Cairo runner: {e}"))?;
        let mut chain = Chain {
            runner,
            profiler: None,
            compiled_info: (compiled.metadata_config(), compiled.contracts_info.clone()),
            program: compiled.program,
            locations: compiled.locations,
            tracer: None,
            harness,
            state: StarknetState::default(),
            classes: Vec::new(),
            registry: Felt252::ZERO,
            value_token: Felt252::ZERO,
            timestamp: 1_700_000_000,
            number: 1,
            tx: 0,
            slot_trace: Vec::new(),
        };
        let out = chain.harness_call("classes", &[])?;
        chain.classes = out.0;
        let (rc, _) = chain.harness_call("registry_class", &[])?;
        // [registry, value token, (name, class hash) of each precompile class]
        let [rc, vc, pcs @ ..] = rc.as_slice() else { bail!("expected registry, value token and precompile classes") };
        if pcs.is_empty() || pcs.len() % 2 != 0 {
            bail!("expected (name, class hash) pairs of the precompile classes");
        }
        let (rc, vc, pcs) = (*rc, *vc, pcs.to_vec());
        chain.registry = chain.deploy_infra(rc, "alias registry")?;
        chain.value_token = chain.deploy_infra(vc, "value token")?;
        let t = chain.value_token;
        chain.registry_admin("set_value_token", &[t])?;
        for p in pcs.chunks(2) {
            chain.registry_admin("declare", p)?;
        }
        Ok(chain)
    }

    /// Deploy an infrastructure contract (no constructor args) as the admin account 1.
    fn deploy_infra(&mut self, class: Felt252, what: &str) -> Result<Felt252> {
        self.deploy_raw(class, Felt252::from(1u64), 0, &[]).with_context(|| format!("deploying the {what}"))
    }

    /// Deploy class hash `class` as `deployer` with raw constructor calldata
    /// (a native Cairo contract); returns its address.
    pub fn deploy_raw(&mut self, class: Felt252, deployer: Felt252, salt: u64, args: &[Felt252]) -> Result<Felt252> {
        let mut a = vec![class, Felt252::from(salt), deployer, self.timestamp.into(), self.number.into(), Felt252::ZERO];
        a.push(Felt252::from(args.len() as u64));
        a.extend_from_slice(args);
        let (out, _) = self.harness_call("deploy", &a)?;
        if out.first() != Some(&Felt252::ZERO) {
            bail!("deploy failed: {}", panic_reason(out.get(1..).unwrap_or_default()));
        }
        Ok(out[1])
    }

    /// Steps of a call to `to` (an instance of class number `class`) as
    /// `caller` would make it next (with `value`, through
    /// `__evm_call_value`), by Sierra function, largest first. Runs the
    /// entry point as the top frame on a copy of the current state, so it
    /// takes the path the real call takes; steps of other contracts it
    /// calls (the registry, split parts) are not included.
    pub fn profile_call(&mut self, class: usize, caller: Felt252, to: Felt252, calldata: &[u8], value: [u8; 32]) -> Result<Vec<(String, usize)>> {
        if self.profiler.is_none() {
            let (meta, info) = self.compiled_info.clone();
            let r = SierraCasmRunner::new(self.program.clone(), Some(meta), info, Some(ProfilingInfoCollectionConfig::default()))
                .map_err(|e| anyhow!("preparing the profiling runner: {e}"))?;
            self.profiler = Some(r);
        }
        let paid = value != [0u8; 32];
        let class_hash = *self.classes.get(class).context("no such class")?;
        let entry = if paid { "__evm_call_value" } else { "__evm_call" };
        let id = self
            .compiled_info
            .1
            .get(&class_hash)
            .and_then(|c| c.externals.get(&selector(entry)))
            .with_context(|| format!("class has no `{entry}`"))?
            .clone();
        let func = self.program.funcs.iter().find(|f| f.id == id).cloned().context("entry point missing from program")?;
        let enter = self.function("enter")?;
        let a = vec![caller, to, self.timestamp.into(), self.number.into(), Felt252::from(self.tx + 1)];
        let entered = self
            .runner
            .run_function_with_starknet_context(&enter, vec![Arg::Array(a.into_iter().map(Arg::Value).collect())], Some(GAS), self.state.clone())
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?
            .starknet_state;
        let enc = encode_bytes(calldata);
        let mut args = vec![Felt252::from(enc.len() as u64)];
        args.extend(enc);
        if paid {
            let (lo, hi) = split_word(value);
            args.extend([lo, hi]);
        }
        let res = self
            .profiler
            .as_ref()
            .unwrap()
            .run_function_with_starknet_context(&func, vec![Arg::Array(args.into_iter().map(Arg::Value).collect())], Some(GAS), entered)
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        let info = res.profiling_info.context("profiler returned no data")?;
        let mut entries: Vec<(usize, String)> =
            self.program.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
        entries.sort();
        let mut by_fn: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        for (idx, w) in info.sierra_statement_weights.iter_sorted_by_key(|(k, _)| k.0) {
            let i = entries.partition_point(|(e, _)| *e <= idx.0);
            let name = if i == 0 { "?".to_string() } else { entries[i - 1].1.clone() };
            *by_fn.entry(name).or_default() += *w;
        }
        let mut out: Vec<(String, usize)> = by_fn.into_iter().collect();
        out.sort_by(|a, b| b.1.cmp(&a.1));
        Ok(out)
    }

    /// Re-run a call to `to` (an instance of class number `class`) as the
    /// top frame on a copy of the current state, tracing it, and return the
    /// last statements it executed in contract code. Meant for a call that
    /// just reverted or failed: such a call changed no state, so the re-run
    /// takes the same path. Calls it makes to other contracts are not traced.
    pub fn trace_call(
        &mut self,
        class: usize,
        caller: Felt252,
        to: Felt252,
        calldata: &[u8],
        value: [u8; 32],
    ) -> Result<Traced> {
        use cairo_lang_sierra::extensions::core::CoreConcreteLibfunc;
        use cairo_lang_sierra::program::GenStatement;
        if self.tracer.is_none() {
            let b = cairo_lang_runnable_utils::builder::RunnableBuilder::new(self.program.clone(), Some(self.compiled_info.0.clone()))
                .map_err(|e| anyhow!("preparing the tracer: {e}"))?;
            self.tracer = Some(b);
        }
        let paid = value != [0u8; 32];
        let class_hash = *self.classes.get(class).context("no such class")?;
        let entry = if paid { "__evm_call_value" } else { "__evm_call" };
        let id = self
            .compiled_info
            .1
            .get(&class_hash)
            .and_then(|c| c.externals.get(&selector(entry)))
            .with_context(|| format!("class has no `{entry}`"))?
            .clone();
        let func = self.program.funcs.iter().find(|f| f.id == id).cloned().context("entry point missing from program")?;
        // The context `call` gives the callee, on a copy of the state.
        let enter = self.function("enter")?;
        let a = vec![caller, to, self.timestamp.into(), self.number.into(), Felt252::from(self.tx)];
        let entered = self
            .runner
            .run_function_with_starknet_context(&enter, vec![Arg::Array(a.into_iter().map(Arg::Value).collect())], Some(GAS), self.state.clone())
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?
            .starknet_state;
        let enc = encode_bytes(calldata);
        let mut args = vec![Felt252::from(enc.len() as u64)];
        args.extend(enc);
        if paid {
            let (lo, hi) = split_word(value);
            args.extend([lo, hi]);
        }
        let (mut hp, ctx) = self
            .runner
            .prepare_starknet_context(&func, vec![Arg::Array(args.into_iter().map(Arg::Value).collect())], Some(GAS), entered)
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        let data_len = ctx.bytecode.len();
        let res = cairo_lang_runner::casm_run::run_function(
            ctx.bytecode.iter(),
            ctx.builtins,
            |vm| cairo_lang_runner::initialize_vm(vm, data_len),
            &mut hp,
            ctx.hints_dict,
        )
        .map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        let builder = self.tracer.as_ref().unwrap();
        let casm = builder.casm_program();
        let bytecode_len = casm.debug_info.sierra_statement_info.last().map(|i| i.end_offset).unwrap_or(0);
        let header_end = res.relocated_trace.last().map(|e| e.pc).unwrap_or(0);
        let load_offset = header_end + 1;
        let frames = |stack: &[usize], at: usize| -> Vec<(String, u32)> {
            let mut out = Vec::new();
            for s in stack.iter().chain(std::iter::once(&at)) {
                if let Some(locs) = self.locations.get(s) {
                    out.extend(locs.iter().rev().cloned());
                }
            }
            out
        };
        let mut stack: Vec<usize> = Vec::new();
        // The last statements in contract code, with the call stack at each.
        let mut tail: std::collections::VecDeque<(Vec<usize>, usize)> = std::collections::VecDeque::new();
        let mut prev = usize::MAX;
        for step in &res.relocated_trace {
            let Some(pc) = step.pc.checked_sub(load_offset) else { continue };
            if pc >= bytecode_len {
                continue;
            }
            let idx = casm.sierra_statement_index_by_pc(pc).0;
            if idx != prev {
                prev = idx;
                // Consecutive statements of one source line in one frame count once.
                let repeat = tail.back().is_some_and(|(st, i)| *st == stack && self.locations.get(i) == self.locations.get(&idx));
                if !repeat && self.locations.contains_key(&idx) {
                    if tail.len() == TRACE_TAIL {
                        tail.pop_front();
                    }
                    tail.push_back((stack.clone(), idx));
                }
            }
            match builder.sierra_program().statements.get(idx) {
                Some(GenStatement::Invocation(inv)) => {
                    if matches!(builder.registry().get_libfunc(&inv.libfunc_id), Ok(CoreConcreteLibfunc::FunctionCall(_) | CoreConcreteLibfunc::CouponCall(_))) {
                        stack.push(idx);
                    }
                }
                Some(GenStatement::Return(_)) => {
                    stack.pop();
                }
                None => {}
            }
        }
        Ok(Traced { tail: tail.into_iter().map(|(st, idx)| (st.len(), frames(&st, idx))).collect() })
    }

    /// Call `entry` on `to` as `caller` with raw arguments; panics become errors.
    pub fn invoke(&mut self, caller: Felt252, to: Felt252, entry: &str, args: &[Felt252]) -> Result<Vec<Felt252>> {
        self.invoke_measured(caller, to, entry, args).map(|(out, _)| out)
    }

    /// `invoke`, with the resources the call used (native baselines in `bench`).
    pub fn invoke_measured(
        &mut self,
        caller: Felt252,
        to: Felt252,
        entry: &str,
        args: &[Felt252],
    ) -> Result<(Vec<Felt252>, Usage)> {
        let mut a = vec![caller, to, selector(entry), self.timestamp.into(), self.number.into(), 0u64.into()];
        a.push(Felt252::from(args.len() as u64));
        a.extend_from_slice(args);
        let (out, usage) = self.harness_call("call", &a)?;
        if out.first() != Some(&Felt252::ZERO) {
            bail!("{entry} failed: {}", panic_reason(out.get(1..).unwrap_or_default()));
        }
        Ok((out[1..].to_vec(), usage))
    }

    /// Give the test account `at` a class, as every Starknet account has
    /// (the harness's own class; nothing calls it): `get_class_hash_at`
    /// then sees a deployed contract there, as on a network.
    pub fn place_account(&mut self, at: Felt252) -> Result<()> {
        let (out, _) = self.harness_call("place_account", &[at])?;
        if out.first() != Some(&Felt252::ZERO) {
            bail!("placing account {at:#x}: {}", panic_reason(out.get(1..).unwrap_or_default()));
        }
        Ok(())
    }

    /// Give `to` `amount` value tokens (test funding).
    pub fn mint(&mut self, to: Felt252, amount: [u8; 32]) -> Result<()> {
        let (lo, hi) = split_word(amount);
        let t = self.value_token;
        self.invoke(Felt252::from(1u64), t, "mint", &[to, lo, hi]).map(|_| ())
    }

    /// Value-token balance of a Starknet address, as a big-endian word.
    pub fn balance(&mut self, of: Felt252) -> Result<[u8; 32]> {
        let t = self.value_token;
        let out = self.invoke(Felt252::ZERO, t, "balance_of", &[of])?;
        let [lo, hi] = out.as_slice() else { bail!("unexpected balance_of result") };
        let lo: u128 = lo.to_biguint().try_into()?;
        let hi: u128 = hi.to_biguint().try_into()?;
        let mut w = [0u8; 32];
        w[..16].copy_from_slice(&hi.to_be_bytes());
        w[16..].copy_from_slice(&lo.to_be_bytes());
        Ok(w)
    }

    fn function(&self, name: &str) -> Result<Function> {
        let id = self.harness.externals.get(&selector(name)).with_context(|| format!("harness has no `{name}`"))?;
        self.program.funcs.iter().find(|f| &f.id == id).cloned().context("harness function missing from program")
    }

    /// Run a harness entry point; returns its serialized result and the
    /// resources it used.
    fn harness_call(&mut self, name: &str, args: &[Felt252]) -> Result<(Vec<Felt252>, Usage)> {
        let func = self.function(name)?;
        let state = std::mem::take(&mut self.state);
        let t0 = std::time::Instant::now();
        let (mut hp, ctx) = self
            .runner
            .prepare_starknet_context(&func, vec![Arg::Array(args.iter().cloned().map(Arg::Value).collect())], Some(GAS), state)
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        let t1 = std::time::Instant::now();
        let res = self.runner.run_function_with_prepared_starknet_context(&func, &mut hp, ctx).map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        if std::env::var_os("HD_TRACE_CALLS").is_some() {
            eprintln!("harness {name}: prepare {:.3}s run {:.3}s, {} statements, {} steps", (t1 - t0).as_secs_f64(), t1.elapsed().as_secs_f64(), self.program.statements.len(), res.used_resources.basic_resources.n_steps);
        }
        self.state = res.starknet_state;
        let r = &res.used_resources.basic_resources;
        let mod_ops = r
            .builtin_instance_counter
            .iter()
            .filter(|(k, _)| matches!(k.to_str(), "add_mod" | "mul_mod"))
            .map(|(_, n)| *n)
            .sum();
        let steps = Usage {
            steps: r.n_steps,
            mod_ops,
            builtins: r.builtin_instance_counter.iter().map(|(k, n)| (k.to_str().to_string(), *n)).collect(),
            syscalls: res.used_resources.syscalls.iter().map(|(k, n)| (k.clone(), *n)).collect(),
        };
        match res.value {
            RunResultValue::Success(v) => {
                let [start, end] = v.as_slice() else { bail!("unexpected harness return shape") };
                let (s, e) = (felt_u64(start)? as usize, felt_u64(end)? as usize);
                let felts: Vec<Felt252> = (s..e).map(|i| res.memory[i].unwrap_or_default()).collect();
                // The entry point returns a serialized Span: [len, items...].
                Ok((felts.get(1..).unwrap_or_default().to_vec(), steps))
            }
            RunResultValue::Panic(data) => bail!("harness `{name}` panicked: {}", panic_reason(&data)),
        }
    }

    /// Deploy class number `class`; on success returns the address and the
    /// events the constructor emitted.
    pub fn deploy(
        &mut self,
        class: usize,
        deployer: Felt252,
        salt: u64,
        args: &[u8],
    ) -> Result<std::result::Result<(Felt252, Vec<Event>), Outcome>> {
        let class_hash = *self.classes.get(class).context("no such class")?;
        let enc = encode_bytes(args);
        self.tx += 1;
        let mut a = vec![
            class_hash,
            Felt252::from(salt),
            deployer,
            self.timestamp.into(),
            self.number.into(),
            Felt252::from(self.tx),
        ];
        // Constructor calldata `[-1, registry, len, chunks...]`: the
        // ABI-encoded Solidity arguments (rt::abi::ctor_data).
        a.push(Felt252::from(enc.len() as u64 + 2));
        a.push(-Felt252::ONE);
        a.push(self.registry);
        a.extend(enc);
        let (out, _) = self.harness_call("deploy", &a)?;
        if out.first() == Some(&Felt252::ZERO) {
            let addr = out[1];
            Ok(Ok((addr, self.drain_events(addr)?)))
        } else {
            Ok(Err(classify_panic(&out[1..])))
        }
    }

    /// Call `__evm_call` on `to` as `caller` with EVM calldata. With a
    /// nonzero `value` the caller first approves `to` for it and the call
    /// goes to `__evm_call_value`, as an account's multicall would.
    pub fn call(&mut self, caller: Felt252, to: Felt252, calldata: &[u8], value: [u8; 32]) -> Result<CallResult> {
        self.tx += 1;
        let paid = value != [0u8; 32];
        if paid {
            let (lo, hi) = split_word(value);
            let t = self.value_token;
            self.invoke(caller, t, "approve", &[to, lo, hi])?;
        }
        let enc = encode_bytes(calldata);
        let mut a = vec![
            caller,
            to,
            selector(if paid { "__evm_call_value" } else { "__evm_call" }),
            self.timestamp.into(),
            self.number.into(),
            Felt252::from(self.tx),
        ];
        // Serialized calldata of `__evm_call(calldata: Span<felt252>[, value: u256])`.
        a.push(Felt252::from(enc.len() as u64 + 1 + if paid { 2 } else { 0 }));
        a.push(Felt252::from(enc.len() as u64));
        a.extend(enc);
        if paid {
            let (lo, hi) = split_word(value);
            a.extend([lo, hi]);
        }
        let (out, usage) = self.harness_call("call", &a)?;
        let outcome = if out.first() == Some(&Felt252::ZERO) {
            // [0, span_len, byte_len, chunks...]
            Outcome::Success(decode_bytes(out.get(2..).unwrap_or_default())?)
        } else {
            classify_panic(&out[1..])
        };
        // Always drain, so events of a failed call never leak into the next one.
        let events = self.drain_events(to)?;
        let events = if matches!(outcome, Outcome::Success(_)) { events } else { Vec::new() };
        Ok(CallResult { outcome, events, steps: usage.steps, mod_ops: usage.mod_ops, usage })
    }

    /// Call entry point `entry` on `to` as `caller` with Serde calldata `args`
    /// (a typed entry point, as a wallet would), counted as a transaction
    /// like [`Chain::call`]. The outcome's success data is the returned
    /// felts, each as 32 big-endian bytes; a revert is classified like
    /// `__evm_call`'s.
    pub fn call_entry(&mut self, caller: Felt252, to: Felt252, entry: &str, args: &[Felt252]) -> Result<(std::result::Result<Vec<Felt252>, Outcome>, CallResult)> {
        self.tx += 1;
        let mut a = vec![caller, to, selector(entry), self.timestamp.into(), self.number.into(), Felt252::from(self.tx)];
        a.push(Felt252::from(args.len() as u64));
        a.extend_from_slice(args);
        let (out, usage) = self.harness_call("call", &a)?;
        let r = if out.first() == Some(&Felt252::ZERO) { Ok(out[1..].to_vec()) } else { Err(classify_panic(&out[1..])) };
        let events = self.drain_events(to)?;
        let events = if r.is_ok() { events } else { Vec::new() };
        let outcome = match &r {
            Ok(_) => Outcome::Success(Vec::new()),
            Err(o) => o.clone(),
        };
        Ok((r, CallResult { outcome, events, steps: usage.steps, mod_ops: usage.mod_ops, usage }))
    }

    /// Call the alias registry as its admin (the account that deployed it).
    fn registry_admin(&mut self, entry: &str, args: &[Felt252]) -> Result<()> {
        let r = self.registry;
        self.invoke(Felt252::from(1u64), r, entry, args).map(|_| ()).context("alias registry")
    }

    /// Declare class number `class` as what `new <name>(...)` deploys.
    pub fn declare(&mut self, name: &str, class: usize) -> Result<()> {
        let c = *self.classes.get(class).context("no such class")?;
        self.registry_admin("declare", &[selector(name), c])
    }

    /// Contracts registered since the last call: (Starknet address, alias,
    /// selector of the Solidity name). Includes contracts created by contracts.
    pub fn registered(&mut self) -> Result<Vec<(Felt252, [u8; 20], Felt252)>> {
        let r = self.registry;
        let mut out = Vec::new();
        for e in self.drain_events(r)? {
            // `Registered` only (not `AccountRegistered`), data: [contract, alias.low, alias.high]
            if e.keys.first() != Some(&selector("Registered")) {
                continue;
            }
            let [c, lo, hi] = e.data.as_slice() else { continue };
            let lo: u128 = lo.to_biguint().try_into()?;
            let hi: u128 = hi.to_biguint().try_into()?;
            let mut w = [0u8; 32];
            w[..16].copy_from_slice(&hi.to_be_bytes());
            w[16..].copy_from_slice(&lo.to_be_bytes());
            let name = self.invoke(Felt252::ZERO, *c, "__hd_name", &[])?;
            out.push((*c, w[12..].try_into().unwrap(), name.first().copied().unwrap_or_default()));
        }
        Ok(out)
    }

    /// `linkersymbol("...:name")` resolves to `alias`.
    pub fn set_library(&mut self, name: &str, alias: [u8; 20]) -> Result<()> {
        let (lo, hi) = split_alias(alias);
        self.registry_admin("set_library", &[selector(name), lo, hi])
    }

    /// The next contract `deployer` deploys gets `alias` (a link target).
    pub fn pin(&mut self, deployer: Felt252, alias: [u8; 20]) -> Result<()> {
        let (lo, hi) = split_alias(alias);
        self.registry_admin("pin", &[deployer, lo, hi])
    }

    /// Calls to the native contract linked at `alias` go through adapter class number `class`.
    pub fn set_adapter(&mut self, alias: [u8; 20], class: usize) -> Result<()> {
        let c = *self.classes.get(class).context("no such class")?;
        let (lo, hi) = split_alias(alias);
        self.registry_admin("set_adapter", &[lo, hi, c])
    }

    /// Resolve `alias` to an existing Starknet contract.
    pub fn link(&mut self, alias: [u8; 20], target: Felt252) -> Result<()> {
        let (lo, hi) = split_alias(alias);
        self.registry_admin("link", &[lo, hi, target])
    }

    /// `account` calls the registry's `register_account()`: contracts that
    /// see it at the low 160 bits of its address can then pay it value.
    pub fn register_account(&mut self, account: Felt252) -> Result<()> {
        let r = self.registry;
        self.invoke(account, r, "register_account", &[]).map(|_| ())
    }

    /// `account` claims Ethereum address `eth` as its alias with a
    /// `personal_sign` signature (r, s, y_parity) over its Starknet address.
    pub fn claim(&mut self, account: Felt252, eth: [u8; 20], r: [u8; 32], s: [u8; 32], y_parity: bool) -> Result<()> {
        let (lo, hi) = split_alias(eth);
        let half = |b: &[u8; 32]| {
            (Felt252::from(u128::from_be_bytes(b[16..].try_into().unwrap())), Felt252::from(u128::from_be_bytes(b[..16].try_into().unwrap())))
        };
        let (rl, rh) = half(&r);
        let (sl, sh) = half(&s);
        let args = [lo, hi, rl, rh, sl, sh, Felt252::from(u64::from(y_parity))];
        let r = self.registry;
        self.invoke(account, r, "claim", &args).map(|_| ()).context("alias claim")
    }

    /// The 160-bit EVM address (alias) of a deployed contract.
    pub fn alias(&mut self, addr: Felt252) -> Result<[u8; 20]> {
        let mut a = vec![Felt252::ZERO, addr, selector("__hd_alias"), self.timestamp.into(), self.number.into(), 0u64.into()];
        a.push(Felt252::ZERO);
        let (out, _) = self.harness_call("call", &a)?;
        let [ok, low, high] = out.as_slice() else { bail!("unexpected __hd_alias result {out:?}") };
        if *ok != Felt252::ZERO {
            bail!("reading alias failed");
        }
        let low: u128 = low.to_biguint().try_into()?;
        let high: u128 = high.to_biguint().try_into()?;
        let mut w = [0u8; 32];
        w[..16].copy_from_slice(&high.to_be_bytes());
        w[16..].copy_from_slice(&low.to_be_bytes());
        Ok(w[12..].try_into().unwrap())
    }

    /// Read an EVM storage slot of a deployed contract.
    pub fn sload(&mut self, addr: Felt252, slot: [u8; 32]) -> Result<[u8; 32]> {
        let hi = u128::from_be_bytes(slot[..16].try_into().unwrap());
        let lo = u128::from_be_bytes(slot[16..].try_into().unwrap());
        // Serialized `__hd_sload(slot: u256)` calldata: [low, high].
        let mut a = vec![Felt252::ZERO, addr, selector("__hd_sload"), self.timestamp.into(), self.number.into(), 0u64.into()];
        a.extend([Felt252::from(2u64), Felt252::from(lo), Felt252::from(hi)]);
        let (out, _) = self.harness_call("call", &a)?;
        if out.first() != Some(&Felt252::ZERO) {
            bail!("reading storage failed: {}", panic_reason(&out[1..]));
        }
        // [0, low, high]: a u256 return value serializes without a length prefix.
        let [_, low, high] = out.as_slice() else { bail!("unexpected __hd_sload result {out:?}") };
        let low: u128 = low.to_biguint().try_into()?;
        let high: u128 = high.to_biguint().try_into()?;
        let mut word = [0u8; 32];
        word[..16].copy_from_slice(&high.to_be_bytes());
        word[16..].copy_from_slice(&low.to_be_bytes());
        Ok(word)
    }

    /// The whole chain state, to return to later (`restore`): each Foundry
    /// test runs on the state `setUp` left.
    pub fn snapshot(&self) -> Snapshot {
        Snapshot { state: self.state.clone(), timestamp: self.timestamp, number: self.number, tx: self.tx }
    }

    pub fn restore(&mut self, s: &Snapshot) {
        self.state = s.state.clone();
        self.timestamp = s.timestamp;
        self.number = s.number;
        self.tx = s.tx;
    }

    /// Events emitted by `addr` since the last drain, in order.
    pub fn drain_events(&mut self, addr: Felt252) -> Result<Vec<Event>> {
        let mut events = Vec::new();
        loop {
            let (out, _) = self.harness_call("pop_log", &[addr])?;
            if out.is_empty() {
                return Ok(events);
            }
            let nk = felt_u64(&out[0])? as usize;
            let keys = out[1..1 + nk].to_vec();
            let nd = felt_u64(&out[1 + nk])? as usize;
            let data = out[2 + nk..2 + nk + nd].to_vec();
            if keys.len() == 1 && keys[0] == Felt252::from_bytes_be_slice(b"hd.slot_trace") {
                self.slot_trace.push((addr, data));
                continue;
            }
            events.push(Event { keys, data });
        }
    }
}

fn short_string(f: &Felt252) -> Option<String> {
    let bytes = f.to_bytes_be();
    let s: Vec<u8> = bytes.iter().copied().skip_while(|b| *b == 0).collect();
    (!s.is_empty() && s.iter().all(|b| b.is_ascii_graphic() || *b == b' ')).then(|| String::from_utf8(s).unwrap())
}

fn panic_reason(data: &[Felt252]) -> String {
    data.iter()
        .map(|f| short_string(f).unwrap_or_else(|| format!("{f:#x}")))
        .filter(|s| s != "ENTRYPOINT_FAILED")
        .collect::<Vec<_>>()
        .join(", ")
}

/// Turn a panic payload into an EVM-level outcome.
fn classify_panic(data: &[Felt252]) -> Outcome {
    if data.first().and_then(short_string).as_deref() == Some("hd_revert") {
        if let Ok(bytes) = decode_bytes(&data[1..]) {
            return Outcome::Revert(bytes);
        }
    }
    Outcome::Failure(panic_reason(data))
}
