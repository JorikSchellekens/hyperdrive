//! `hyperdrive run`, `diff` and `test`: execute steps locally on the compiled
//! Cairo and (for diff/test) on revm with solc's bytecode, side by side.
//!
//! Steps (one per CLI argument or scenario line):
//!
//! ```text
//! deploy Token("Hyper", "HYP", 1000) as token   deploy a contract of the file
//! deploy 5                                      deploy the main contract
//! from bob                                      default sender from now on
//! transfer(bob, 100)                            call the last deployed instance
//! bob: token.transfer(vault, 5)                 explicit sender and instance
//! ```
//!
//! Accounts (alice, bob, carol, dave) and instance names are accepted
//! wherever an address is expected and are printed back as names.

use std::collections::HashMap;
use std::path::Path;

use alloy_json_abi::JsonAbi;
use alloy_primitives::Address;
use anyhow::{Context, Result, anyhow, bail};
use hd_cairo::{Chain, Outcome as SnOutcome};
use hd_evm::{Evm, Outcome as EvmOutcome};
use owo_colors::{OwoColorize, Stream::Stdout};
use starknet_types_core::felt::Felt;

use crate::abi::{self, Call, Names};
use crate::pipeline::{self, Built};
use crate::project::Options;
use crate::ui;

pub struct RunArgs<'a> {
    /// Constructor arguments of the main contract, used when the steps do
    /// not start with a deployment.
    pub ctor_args: &'a str,
    pub from: &'a str,
    pub steps: &'a [String],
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

// ---- steps -------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    /// `contract` None = the main contract.
    Deploy { contract: Option<String>, args: String, name: Option<String> },
    From(String),
    Call { from: Option<String>, target: Option<String>, text: String },
}

fn is_ident(s: &str) -> bool {
    let mut c = s.chars();
    c.next().is_some_and(|f| f.is_ascii_alphabetic() || f == '_') && c.all(|x| x.is_ascii_alphanumeric() || x == '_' || x == '$')
}

pub fn parse_step(line: &str) -> Result<Step> {
    let line = line.trim();
    if let Some(rest) = line.strip_prefix("deploy ").or_else(|| (line == "deploy").then_some("")) {
        let rest = rest.trim();
        // `... as name`
        let (body, name) = match rest.rsplit_once(" as ") {
            Some((b, n)) if is_ident(n.trim()) => (b.trim(), Some(n.trim().to_string())),
            _ => (rest, None),
        };
        if let Some(open) = body.find('(') {
            let head = &body[..open];
            if is_ident(head) && head.starts_with(|c: char| c.is_ascii_uppercase()) && body.ends_with(')') {
                return Ok(Step::Deploy {
                    contract: Some(head.to_string()),
                    args: body[open + 1..body.len() - 1].trim().to_string(),
                    name,
                });
            }
        }
        return Ok(Step::Deploy { contract: None, args: body.to_string(), name });
    }
    if let Some(who) = line.strip_prefix("from ") {
        return Ok(Step::From(who.trim().to_string()));
    }
    // `[sender:] [instance.]name(args)`
    let (from, call) = match line.split_once(':') {
        Some((who, rest)) if is_ident(who.trim()) || who.trim().starts_with("0x") => (Some(who.trim().to_string()), rest.trim()),
        _ => (None, line),
    };
    let open = call.find('(').ok_or_else(|| anyhow!("expected `name(args)`, `deploy ...` or `from <account>`, got `{line}`"))?;
    let (target, text) = match call[..open].split_once('.') {
        Some((inst, _)) => (Some(inst.trim().to_string()), call[inst.len() + 1..].trim().to_string()),
        None => (None, call.to_string()),
    };
    Ok(Step::Call { from, target, text })
}

// ---- observations --------------------------------------------------------

/// One normalized observation, comparable across engines.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Obs {
    Ok(Vec<u8>),
    Revert(Vec<u8>),
    Fail(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Ev {
    emitter: Address,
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
fn sn_event(emitter: Address, e: &hd_cairo::Event) -> Ev {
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
    Ev { emitter, topics, data }
}

fn evm_event(l: &hd_evm::Log) -> Ev {
    Ev { emitter: l.address, topics: l.topics.clone(), data: l.data.clone() }
}

fn same(a: &Obs, b: &Obs) -> bool {
    match (a, b) {
        // Exceptional halts carry engine-specific reasons; both failing is a match.
        (Obs::Fail(_), Obs::Fail(_)) => true,
        _ => a == b,
    }
}

// ---- output ----------------------------------------------------------------

/// Output for one step: printed unless quiet and matching.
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
    fn print(self, quiet: bool) {
        if !quiet || !self.ok {
            for l in self.lines {
                println!("{l}");
            }
        }
    }
}

// ---- engine ----------------------------------------------------------------

struct Instance {
    name: String,
    contract: usize,
    sn: Felt,
    /// 160-bit address: the Starknet alias, equal to the EVM address in diffs.
    alias: Address,
    evm: Option<Address>,
}

struct Engine<'a> {
    built: &'a Built,
    abis: Vec<JsonAbi>,
    chain: Chain,
    evm: Option<Evm>,
    names: Names,
    instances: Vec<Instance>,
    /// Deployments per deployer: the CREATE nonce on both engines.
    deploys: HashMap<u128, u64>,
    from: String,
    quiet: bool,
    stats: Stats,
}

impl Engine<'_> {
    fn diff(&self) -> bool {
        self.evm.is_some()
    }

    fn abis(&self) -> Vec<&JsonAbi> {
        self.abis.iter().collect()
    }

    fn describe(&self, call: Option<&Call>, o: &Obs) -> String {
        match o {
            Obs::Ok(d) => match call {
                Some(c) => abi::fmt_return(&c.func, d, &self.names),
                None => "deployed".into(),
            },
            Obs::Revert(d) => format!("reverted: {}", abi::fmt_revert(&self.abis(), d, &self.names)),
            Obs::Fail(m) => format!("failed: {m}"),
        }
    }

    fn fmt_event(&self, e: &Ev, called: Address) -> String {
        let who = if e.emitter == called {
            String::new()
        } else {
            format!("{}.", self.names.name_of(&e.emitter).map(String::from).unwrap_or_else(|| e.emitter.to_string()))
        };
        format!("{} {who}{}", "event".if_supports_color(Stdout, |t| t.dimmed()), abi::fmt_event(&self.abis(), &e.topics, &e.data, &self.names))
    }

    /// Starknet events of every instance since the last call. Events are
    /// grouped per emitter: Starknet exposes them per contract, so the order
    /// between different emitters is not compared.
    fn drain_sn(&mut self) -> Result<Vec<Ev>> {
        let mut out = Vec::new();
        for i in &self.instances {
            for e in self.chain.drain_events(i.sn)? {
                out.push(sn_event(i.alias, &e));
            }
        }
        Ok(out)
    }

    fn event_diff(&self, b: &mut Block, evm: &[Ev], sn: &[Ev], called: Address) {
        b.push(format!("events differ: evm emitted {}, starknet {}", evm.len(), sn.len()));
        for e in evm {
            b.push(format!("  evm      {}", self.fmt_event(e, called)));
        }
        for e in sn {
            b.push(format!("  starknet {}", self.fmt_event(e, called)));
        }
    }

    fn deploy(&mut self, contract: Option<&str>, args: &str, name: Option<&str>) -> Result<()> {
        let idx = match contract {
            None => 0,
            Some(c) => self.built.contracts.iter().position(|u| u.contract.name == c).ok_or_else(|| {
                let have: Vec<_> = self.built.contracts.iter().map(|u| u.contract.name.as_str()).collect();
                anyhow!("no deployable contract `{c}` in this file; available: {}", have.join(", "))
            })?,
        };
        let cname = self.built.contracts[idx].contract.name.clone();
        let name = match name {
            Some(n) => n.to_string(),
            None => {
                let base = cname.to_lowercase();
                let mut n = base.clone();
                let mut k = 2;
                while self.names.contains(&n) {
                    n = format!("{base}{k}");
                    k += 1;
                }
                n
            }
        };
        if self.names.contains(&name) {
            bail!("the name `{name}` is already taken");
        }
        let ctor = abi::constructor_args(&self.abis[idx], args, &self.names).with_context(|| format!("deploying {cname}"))?;
        let deployer = self.names.account(&self.from)?;
        let nonce = *self.deploys.get(&deployer).unwrap_or(&0);
        self.deploys.insert(deployer, nonce + 1);

        let (sn, sn_events) = match self.chain.deploy(idx, Felt::from(deployer), nonce + 1, &ctor)? {
            Ok(x) => x,
            Err(o) => bail!("constructor of {cname} failed on Starknet: {}", self.describe(None, &sn_obs(&o))),
        };
        let alias = Address::from(self.chain.alias(sn)?);
        let sn_events: Vec<Ev> = sn_events.iter().map(|e| sn_event(alias, e)).collect();
        let code = self.built.contracts[idx].contract.bytecode.clone();
        let evm_dep = match self.evm.as_mut() {
            Some(e) => {
                let from = hd_evm::address(deployer);
                e.set_nonce(from, nonce);
                match e.deploy(from, &code, &ctor)? {
                    Ok((a, logs)) => Some((a, logs.iter().map(evm_event).collect::<Vec<_>>())),
                    Err(o) => bail!("constructor of {cname} failed on the EVM: {}", self.describe(None, &evm_obs(&o))),
                }
            }
            None => None,
        };
        self.names.add(&name, alias);

        let addr_ok = evm_dep.as_ref().is_none_or(|(a, _)| *a == alias);
        let ev_ok = evm_dep.as_ref().is_none_or(|(_, evs)| *evs == sn_events);
        let ok = addr_ok && ev_ok;
        self.stats.mismatches += usize::from(!ok);
        let head = format!(
            "{:<6} deploy {cname}({args}) as {name}  {}",
            self.from,
            format!("{alias} / starknet {sn:#x}").if_supports_color(Stdout, |t| t.dimmed())
        );
        let mut b = Block::new(self.diff(), ok, head);
        if let (false, Some((a, _))) = (addr_ok, &evm_dep) {
            b.push(format!("address differs: evm {a} vs starknet alias {alias}"));
        }
        if let (false, Some((_, evs))) = (ev_ok, &evm_dep) {
            self.event_diff(&mut b, evs, &sn_events, alias);
        }
        for e in &sn_events {
            b.push(self.fmt_event(e, alias));
        }
        b.print(self.quiet);
        self.instances.push(Instance { name, contract: idx, sn, alias, evm: evm_dep.map(|(a, _)| a) });
        Ok(())
    }

    fn call(&mut self, from: Option<&str>, target: Option<&str>, text: &str) -> Result<()> {
        let sender = from.unwrap_or(&self.from).to_string();
        let inst = match target {
            Some(t) => self.instances.iter().position(|i| i.name == t).ok_or_else(|| {
                let have: Vec<_> = self.instances.iter().map(|i| i.name.as_str()).collect();
                anyhow!("no deployed instance `{t}`; deployed: {}", have.join(", "))
            })?,
            None => self.instances.len().checked_sub(1).context("nothing deployed yet: add a `deploy` step first")?,
        };
        let (idx, sn_addr, alias, evm_addr) = {
            let i = &self.instances[inst];
            (i.contract, i.sn, i.alias, i.evm)
        };
        let call = abi::encode_call(&self.abis[idx], text, &self.names)?;
        let who = self.names.account(&sender)?;
        self.stats.calls += 1;

        let r = self.chain.call(Felt::from(who), sn_addr, &call.calldata)?;
        self.stats.cairo_steps += r.steps;
        let sn = sn_obs(&r.outcome);
        let mut sn_events: Vec<Ev> = r.events.iter().map(|e| sn_event(alias, e)).collect();
        let others = self.drain_sn()?;
        if matches!(sn, Obs::Ok(_)) {
            sn_events.extend(others);
        }
        sn_events.sort_by_key(|e| e.emitter);
        let shown = self.describe(Some(&call), &sn);
        let label = if self.instances.len() > 1 { format!("{}.{text}", self.instances[inst].name) } else { text.to_string() };
        let head = format!("{sender:<6} {label:<28} {shown}");

        let mut b = match (self.evm.as_mut(), evm_addr) {
            (Some(e), Some(ea)) => {
                let er = e.call(hd_evm::address(who), ea, &call.calldata)?;
                self.stats.evm_gas += er.gas_used;
                let ev = evm_obs(&er.outcome);
                let mut evm_events: Vec<Ev> = er.logs.iter().map(evm_event).collect();
                evm_events.sort_by_key(|e| e.emitter);
                let ok = same(&sn, &ev) && sn_events == evm_events;
                self.stats.mismatches += usize::from(!ok);
                let mut b = Block::new(true, ok, head);
                if !same(&sn, &ev) {
                    b.push(format!("evm:      {}", self.describe(Some(&call), &ev)));
                    b.push(format!("starknet: {shown}"));
                }
                if sn_events != evm_events {
                    self.event_diff(&mut b, &evm_events, &sn_events, alias);
                }
                b
            }
            _ => Block::new(false, true, head),
        };
        for e in &sn_events {
            b.push(self.fmt_event(e, alias));
        }
        b.print(self.quiet);
        Ok(())
    }

    /// Every slot the EVM run touched must hold the same value on Starknet.
    fn compare_storage(&mut self) -> Result<()> {
        let Some(e) = self.evm.as_ref() else { return Ok(()) };
        for i in &self.instances {
            let Some(ea) = i.evm else { continue };
            for slot in e.storage_slots(ea) {
                self.stats.slots += 1;
                let want = e.sload(ea, slot)?;
                let got = self.chain.sload(i.sn, slot)?;
                if want != got {
                    self.stats.mismatches += 1;
                    println!(
                        "{} {} storage slot 0x{}: evm 0x{} vs starknet 0x{}",
                        "x".if_supports_color(Stdout, |t| t.red().bold().to_string()),
                        i.name,
                        abi::hex(&slot),
                        abi::hex(&want),
                        abi::hex(&got)
                    );
                }
            }
        }
        Ok(())
    }
}

/// Execute the steps; with `diff`, also on revm, comparing everything observable.
pub fn execute(file: &Path, opts: &Options, args: &RunArgs) -> Result<Stats> {
    let mut steps = args.steps.iter().map(|s| parse_step(s)).collect::<Result<Vec<_>>>()?;
    if !steps.iter().any(|s| matches!(s, Step::Deploy { .. })) {
        steps.insert(0, Step::Deploy { contract: None, args: args.ctor_args.to_string(), name: None });
    }
    let built = pipeline::lower(file, opts, true, true)?;
    let compiled = pipeline::compile_for_run(&built)?;
    let abis = built
        .contracts
        .iter()
        .map(|u| serde_json::from_value(u.contract.abi.clone()).with_context(|| format!("reading the ABI of {}", u.contract.name)))
        .collect::<Result<Vec<JsonAbi>>>()?;
    if !args.quiet {
        eprintln!();
    }
    let mut eng = Engine {
        built: &built,
        abis,
        chain: Chain::new(compiled)?,
        evm: args.diff.then(Evm::new),
        names: Names::default(),
        instances: Vec::new(),
        deploys: HashMap::new(),
        from: args.from.to_string(),
        quiet: args.quiet,
        stats: Stats::default(),
    };
    for step in steps {
        match step {
            Step::Deploy { contract, args, name } => eng.deploy(contract.as_deref(), &args, name.as_deref())?,
            Step::From(who) => {
                eng.names.account(&who)?;
                eng.from = who;
            }
            Step::Call { from, target, text } => eng.call(from.as_deref(), target.as_deref(), &text)?,
        }
    }
    eng.compare_storage()?;
    Ok(eng.stats)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps() {
        assert_eq!(
            parse_step("deploy Token(\"a\", 1) as t").unwrap(),
            Step::Deploy { contract: Some("Token".into()), args: "\"a\", 1".into(), name: Some("t".into()) }
        );
        assert_eq!(parse_step("deploy 5").unwrap(), Step::Deploy { contract: None, args: "5".into(), name: None });
        assert_eq!(parse_step("deploy").unwrap(), Step::Deploy { contract: None, args: "".into(), name: None });
        assert_eq!(parse_step("from bob").unwrap(), Step::From("bob".into()));
        assert_eq!(
            parse_step("bob: token.transfer(vault, 5)").unwrap(),
            Step::Call { from: Some("bob".into()), target: Some("token".into()), text: "transfer(vault, 5)".into() }
        );
        assert_eq!(
            parse_step("describe(\"a: b.c\")").unwrap(),
            Step::Call { from: None, target: None, text: "describe(\"a: b.c\")".into() }
        );
    }
}
