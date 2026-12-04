//! `hyperdrive run`, `diff` and `test`: execute calls locally on the compiled
//! Cairo and (for diff/test) on revm with solc's bytecode, side by side.

use std::path::Path;

use alloy_json_abi::JsonAbi;
use anyhow::{Context, Result, bail};
use hd_cairo::{Chain, Outcome as SnOutcome};
use hd_evm::{Evm, Outcome as EvmOutcome};
use owo_colors::{OwoColorize, Stream::Stdout};
use starknet_types_core::felt::Felt;

use crate::abi::{self, Call};
use crate::pipeline;
use crate::project::Options;
use crate::ui;

pub struct RunArgs<'a> {
    pub ctor_args: &'a str,
    pub from: &'a str,
    pub calls: &'a [String],
    /// Also execute on revm and compare.
    pub diff: bool,
    /// Print only mismatches (used by `hyperdrive test`).
    pub quiet: bool,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct Stats {
    pub calls: usize,
    pub slots: usize,
    pub mismatches: usize,
    pub evm_gas: u64,
    pub cairo_steps: usize,
}

/// One normalized observation, comparable across engines.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Obs {
    Ok(Vec<u8>),
    Revert(Vec<u8>),
    Fail(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Ev {
    topics: Vec<[u8; 32]>,
    data: Vec<u8>,
}

fn sn_obs(o: &SnOutcome) -> Obs {
    match o {
        SnOutcome::Success(d) => Obs::Ok(d.clone()),
        SnOutcome::Revert(d) => Obs::Revert(d.clone()),
        SnOutcome::Failure(m) => Obs::Fail(m.clone()),
    }
}

fn evm_obs(o: &EvmOutcome) -> Obs {
    match o {
        EvmOutcome::Success(d) => Obs::Ok(d.clone()),
        EvmOutcome::Revert(d) => Obs::Revert(d.clone()),
        EvmOutcome::Halt(m) => Obs::Fail(m.clone()),
    }
}

fn felt_u128(f: &Felt) -> u128 {
    f.to_biguint().try_into().unwrap_or(0)
}

/// Starknet event (keys = topics as (high, low) pairs, data = `[len, chunks]`).
fn sn_event(e: &hd_cairo::Event) -> Ev {
    let topics = e
        .keys
        .chunks(2)
        .map(|p| {
            let mut w = [0u8; 32];
            w[..16].copy_from_slice(&felt_u128(&p[0]).to_be_bytes());
            w[16..].copy_from_slice(&felt_u128(p.get(1).unwrap_or(&Felt::ZERO)).to_be_bytes());
            w
        })
        .collect();
    let data = hd_cairo::run::decode_bytes(&e.data).unwrap_or_default();
    Ev { topics, data }
}

fn evm_event(l: &hd_evm::Log) -> Ev {
    Ev { topics: l.topics.clone(), data: l.data.clone() }
}

fn same(a: &Obs, b: &Obs) -> bool {
    match (a, b) {
        // Exceptional halts carry engine-specific reasons; both failing is a match.
        (Obs::Fail(_), Obs::Fail(_)) => true,
        _ => a == b,
    }
}

fn describe(abi: &JsonAbi, call: Option<&Call>, o: &Obs) -> String {
    match o {
        Obs::Ok(d) => match call {
            Some(c) => abi::fmt_return(&c.func, d),
            None => "deployed".into(),
        },
        Obs::Revert(d) => format!("reverted: {}", abi::fmt_revert(abi, d)),
        Obs::Fail(m) => format!("failed: {m}"),
    }
}

/// Output for one step (deploy or call): printed unless quiet and matching.
struct Block {
    lines: Vec<String>,
    ok: bool,
}

impl Block {
    fn new(diff: bool, ok: bool, head: String) -> Self {
        let mark = match (diff, ok) {
            (false, _) => " ".to_string(),
            (true, true) => "=".if_supports_color(Stdout, |t| t.green()).to_string(),
            (true, false) => "x".if_supports_color(Stdout, |t| t.red().bold().to_string()).to_string(),
        };
        Block { lines: vec![format!("{mark} {head}")], ok }
    }
    fn push(&mut self, s: String) {
        self.lines.push(format!("    {s}"));
    }
    fn events(&mut self, abi: &JsonAbi, evs: &[Ev]) {
        for e in evs {
            self.push(format!("{} {}", "event".if_supports_color(Stdout, |t| t.dimmed()), abi::fmt_event(abi, &e.topics, &e.data)));
        }
    }
    fn print(self, quiet: bool) {
        if !quiet || !self.ok {
            for l in self.lines {
                println!("{l}");
            }
        }
    }
}

fn event_mismatch(b: &mut Block, abi: &JsonAbi, evm: &[Ev], sn: &[Ev]) {
    if evm != sn {
        b.push(format!("events differ: evm emitted {}, starknet {}", evm.len(), sn.len()));
        for e in evm {
            b.push(format!("  evm      {}", abi::fmt_event(abi, &e.topics, &e.data)));
        }
        for e in sn {
            b.push(format!("  starknet {}", abi::fmt_event(abi, &e.topics, &e.data)));
        }
    }
}

/// Execute the calls; with `diff`, also on revm, comparing everything observable.
pub fn execute(file: &Path, opts: &Options, args: &RunArgs) -> Result<Stats> {
    let built = pipeline::lower(file, opts, true)?;
    let compiled = pipeline::compile_for_run(&built)?;
    let abi: JsonAbi = serde_json::from_value(built.unit.contract.abi.clone()).context("reading contract ABI")?;
    let calls: Vec<Call> = args.calls.iter().map(|c| abi::parse_call(&abi, c, args.from)).collect::<Result<_>>()?;
    let ctor = abi::constructor_args(&abi, args.ctor_args)?;
    let deployer = abi::account(args.from)?;
    if !args.quiet {
        eprintln!();
    }

    let mut chain = Chain::new(compiled)?;
    let mut evm = args.diff.then(Evm::new);
    let name = &built.unit.contract.name;
    let mut stats = Stats { calls: calls.len(), ..Stats::default() };

    // Deploy.
    let (sn_addr, sn_ctor_events) = match chain.deploy(0, Felt::from(deployer), 1, &ctor)? {
        Ok((a, evs)) => (a, evs.iter().map(sn_event).collect::<Vec<_>>()),
        Err(o) => bail!("constructor failed on Starknet: {}", describe(&abi, None, &sn_obs(&o))),
    };
    let evm_deploy = match evm.as_mut() {
        Some(e) => match e.deploy(hd_evm::address(deployer), &built.unit.contract.bytecode, &ctor)? {
            Ok((a, logs)) => Some((a, logs.iter().map(evm_event).collect::<Vec<_>>())),
            Err(o) => bail!("constructor failed on the EVM: {}", describe(&abi, None, &evm_obs(&o))),
        },
        None => None,
    };
    let ctor_ok = evm_deploy.as_ref().is_none_or(|(_, evs)| *evs == sn_ctor_events);
    stats.mismatches += usize::from(!ctor_ok);
    let mut b = Block::new(
        args.diff,
        ctor_ok,
        format!("{:<6} {name}({})  {}", args.from, args.ctor_args, format!("deployed at {sn_addr:#x}").if_supports_color(Stdout, |t| t.dimmed())),
    );
    if let Some((_, evs)) = &evm_deploy {
        event_mismatch(&mut b, &abi, evs, &sn_ctor_events);
    }
    b.events(&abi, &sn_ctor_events);
    b.print(args.quiet);
    let evm_addr = evm_deploy.map(|(a, _)| a);

    // Calls.
    for call in &calls {
        let from = abi::account(&call.from)?;
        let r = chain.call(Felt::from(from), sn_addr, &call.calldata)?;
        stats.cairo_steps += r.steps;
        let sn = sn_obs(&r.outcome);
        let sn_events: Vec<Ev> = r.events.iter().map(sn_event).collect();
        let shown = describe(&abi, Some(call), &sn);
        let head = format!("{:<6} {:<28} {shown}", call.from, call.text);

        let mut b = match (evm.as_mut(), evm_addr) {
            (Some(e), Some(ea)) => {
                let er = e.call(hd_evm::address(from), ea, &call.calldata)?;
                stats.evm_gas += er.gas_used;
                let ev = evm_obs(&er.outcome);
                let evm_events: Vec<Ev> = er.logs.iter().map(evm_event).collect();
                let ok = same(&sn, &ev) && sn_events == evm_events;
                stats.mismatches += usize::from(!ok);
                let mut b = Block::new(true, ok, head);
                if !same(&sn, &ev) {
                    b.push(format!("evm:      {}", describe(&abi, Some(call), &ev)));
                    b.push(format!("starknet: {shown}"));
                }
                event_mismatch(&mut b, &abi, &evm_events, &sn_events);
                b
            }
            _ => Block::new(false, true, head),
        };
        b.events(&abi, &sn_events);
        b.print(args.quiet);
    }

    // Storage: every slot the EVM run touched must hold the same value.
    if let (Some(e), Some(ea)) = (evm.as_ref(), evm_addr) {
        for slot in e.storage_slots(ea) {
            stats.slots += 1;
            let want = e.sload(ea, slot)?;
            let got = chain.sload(sn_addr, slot)?;
            if want != got {
                stats.mismatches += 1;
                println!(
                    "{} storage slot 0x{}: evm 0x{} vs starknet 0x{}",
                    "x".if_supports_color(Stdout, |t| t.red().bold().to_string()),
                    abi::hex(&slot),
                    abi::hex(&want),
                    abi::hex(&got)
                );
            }
        }
    }
    Ok(stats)
}

/// `hyperdrive run` / `hyperdrive diff`. Returns false on any mismatch.
pub fn run(file: &Path, opts: &Options, args: RunArgs) -> Result<bool> {
    let s = execute(file, opts, &args)?;
    eprintln!();
    if args.diff {
        let summary = format!(
            "{} calls, {} storage slots compared, {} mismatch(es). EVM gas {}, Cairo steps {}",
            s.calls, s.slots, s.mismatches, s.evm_gas, s.cairo_steps
        );
        if s.mismatches == 0 {
            ui::ok(&format!("identical behaviour: {summary}"));
        } else {
            ui::error(&summary);
        }
    } else {
        ui::ok(&format!("{} calls, {} Cairo steps", s.calls, s.cairo_steps));
        ui::hint("compare against the EVM with `hyperdrive diff` (same arguments)");
    }
    Ok(s.mismatches == 0)
}
