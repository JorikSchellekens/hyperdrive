//! Execute compiled contracts locally on the Cairo VM, through the generated
//! `Harness` contract (deploys and calls with chosen caller and block context).

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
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
}

/// A local Starknet with hyperdrive's compiled contracts declared.
pub struct Chain {
    runner: SierraCasmRunner,
    program: cairo_lang_sierra::program::Program,
    harness: ContractInfo,
    state: StarknetState,
    /// Class hashes of the compiled contracts, in build order.
    pub classes: Vec<Felt252>,
    /// The HdRegistry every deployed contract registers its alias with.
    pub registry: Felt252,
    pub timestamp: u64,
    pub number: u64,
    tx: u64,
}

const GAS: usize = 4_000_000_000;

fn selector(name: &str) -> Felt252 {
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
            program: compiled.program,
            harness,
            state: StarknetState::default(),
            classes: Vec::new(),
            registry: Felt252::ZERO,
            timestamp: 1_700_000_000,
            number: 1,
            tx: 0,
        };
        let out = chain.harness_call("classes", &[])?;
        chain.classes = out.0;
        let (rc, _) = chain.harness_call("registry_class", &[])?;
        let rc = *rc.first().context("no registry class")?;
        let a = [rc, Felt252::ZERO, Felt252::from(1u64), chain.timestamp.into(), chain.number.into(), Felt252::ZERO];
        let (out, _) = chain.harness_call("deploy", &a)?;
        if out.first() != Some(&Felt252::ZERO) {
            bail!("deploying the alias registry failed: {}", panic_reason(out.get(1..).unwrap_or_default()));
        }
        chain.registry = out[1];
        Ok(chain)
    }

    fn function(&self, name: &str) -> Result<Function> {
        let id = self.harness.externals.get(&selector(name)).with_context(|| format!("harness has no `{name}`"))?;
        self.program.funcs.iter().find(|f| &f.id == id).cloned().context("harness function missing from program")
    }

    /// Run a harness entry point; returns its serialized result and steps.
    fn harness_call(&mut self, name: &str, args: &[Felt252]) -> Result<(Vec<Felt252>, usize)> {
        let func = self.function(name)?;
        let state = std::mem::take(&mut self.state);
        let res = self
            .runner
            .run_function_with_starknet_context(
                &func,
                vec![Arg::Array(args.iter().cloned().map(Arg::Value).collect())],
                Some(GAS),
                state,
            )
            .map_err(|e| anyhow!("Cairo VM error: {e}"))?;
        self.state = res.starknet_state;
        let steps = res.used_resources.basic_resources.n_steps;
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
        let mut a = vec![class_hash, Felt252::from(salt), deployer, self.timestamp.into(), self.number.into()];
        // Serialized calldata of `constructor(registry: felt252, args: Span<felt252>)`.
        a.push(Felt252::from(enc.len() as u64 + 2));
        a.push(self.registry);
        a.push(Felt252::from(enc.len() as u64));
        a.extend(enc);
        let (out, _) = self.harness_call("deploy", &a)?;
        if out.first() == Some(&Felt252::ZERO) {
            let addr = out[1];
            Ok(Ok((addr, self.drain_events(addr)?)))
        } else {
            Ok(Err(classify_panic(&out[1..])))
        }
    }

    /// Call `__evm_call` on `to` as `caller` with EVM calldata.
    pub fn call(&mut self, caller: Felt252, to: Felt252, calldata: &[u8]) -> Result<CallResult> {
        self.tx += 1;
        let enc = encode_bytes(calldata);
        let mut a = vec![
            caller,
            to,
            selector("__evm_call"),
            self.timestamp.into(),
            self.number.into(),
            Felt252::from(self.tx),
        ];
        // Serialized calldata of `__evm_call(calldata: Span<felt252>)`.
        a.push(Felt252::from(enc.len() as u64 + 1));
        a.push(Felt252::from(enc.len() as u64));
        a.extend(enc);
        let (out, steps) = self.harness_call("call", &a)?;
        let outcome = if out.first() == Some(&Felt252::ZERO) {
            // [0, span_len, byte_len, chunks...]
            Outcome::Success(decode_bytes(out.get(2..).unwrap_or_default())?)
        } else {
            classify_panic(&out[1..])
        };
        // Always drain, so events of a failed call never leak into the next one.
        let events = self.drain_events(to)?;
        let events = if matches!(outcome, Outcome::Success(_)) { events } else { Vec::new() };
        Ok(CallResult { outcome, events, steps })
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
