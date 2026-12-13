//! Fail fast: check every step of a `run`, `diff` or scenario against the
//! contracts' ABIs before anything is compiled to Cairo, so a typo costs
//! milliseconds instead of a full compile.
//!
//! The check replays the steps symbolically: deployments bind instance
//! names (to placeholder addresses), senders must be accounts, and every
//! call and constructor argument list must encode against the ABI. Instances
//! created by contracts (`new`) only exist at run time, so calls to a name
//! not bound by a `deploy` step are left to the run.

use std::fmt;

use alloy_json_abi::JsonAbi;
use alloy_primitives::{Address, U256};
use anyhow::{Result, anyhow};

use crate::abi::{self, Names};
use crate::cmd::run::{Step, parse_step};
use crate::pipeline::Built;

/// A step that cannot run, with its position.
#[derive(Debug)]
pub struct StepError {
    /// Index into the user's steps; `None` for the implicit deployment
    /// made from `--args`.
    pub index: Option<usize>,
    pub step: String,
    pub error: anyhow::Error,
}

impl fmt::Display for StepError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.index {
            Some(i) => write!(f, "step {} `{}`: {:#}", i + 1, self.step, self.error),
            None => write!(f, "deploying with --args \"{}\": {:#}", self.step, self.error),
        }
    }
}

impl std::error::Error for StepError {}

/// Parse the user's steps, prepending the implicit deployment when there is
/// none. Returns `(index, text, step)` triples.
pub fn parse(steps: &[String], ctor_args: &str) -> Result<Vec<(Option<usize>, String, Step)>> {
    let mut out = Vec::new();
    for (i, s) in steps.iter().enumerate() {
        let step = parse_step(s).map_err(|error| StepError { index: Some(i), step: s.clone(), error })?;
        out.push((Some(i), s.clone(), step));
    }
    if !out.iter().any(|(_, _, s)| matches!(s, Step::Deploy { .. })) {
        out.insert(0, (None, ctor_args.to_string(), Step::Deploy { contract: None, args: ctor_args.to_string(), name: None, at: None }));
    }
    Ok(out)
}

/// Check the steps against the ABIs of `built.contracts` (in order).
pub fn check(built: &Built, abis: &[JsonAbi], steps: &[(Option<usize>, String, Step)], from: &str) -> Result<()> {
    let mut names = Names::default();
    for (link, l) in &built.unit.config.links {
        if l.native.is_some() {
            if let Ok(a) = names.get(l.evm.trim()) {
                names.add(&link.to_lowercase(), a);
            }
        }
    }
    names.account(from).map_err(|e| anyhow!("--from {from}: {e:#}"))?;
    let mut from = from.to_string();
    // (instance name, contract index), in deployment order.
    let mut instances: Vec<(String, usize)> = Vec::new();
    for (index, text, step) in steps {
        let fail = |error: anyhow::Error| StepError { index: *index, step: text.clone(), error };
        match step {
            Step::Deploy { contract, args, name, at } => {
                let idx = match contract {
                    None => 0,
                    Some(c) => contract_index(built, c).map_err(fail)?,
                };
                let cname = &built.contracts[idx].contract.name;
                let name = name.clone().unwrap_or_else(|| fresh(&names, cname));
                if names.contains(&name) {
                    return Err(fail(anyhow!("the name `{name}` is already taken")).into());
                }
                // An argument naming a contract another step creates
                // (`deploy F(codedata)`) exists only at run time.
                if let Err(e) = abi::constructor_args(&abis[idx], args, &names)
                    && !created_name(&format!("constructor({args})"), &names)
                {
                    return Err(fail(e.context(format!("deploying {cname}"))).into());
                }
                if let Some(at) = at
                    && !at.starts_with("0x")
                    && !built.unit.config.links.contains_key(at)
                {
                    let have: Vec<&str> = built.unit.config.links.keys().map(String::as_str).collect();
                    let hint = abi::suggest(at, have.iter().copied()).map(|s| format!("did you mean `{s}`? ")).unwrap_or_default();
                    return Err(fail(anyhow!(
                        "no link `{at}` in hyperdrive.toml; {hint}links: {}",
                        if have.is_empty() { "none".into() } else { have.join(", ") }
                    ))
                    .into());
                }
                names.add(&name, placeholder(instances.len()));
                instances.push((name, idx));
            }
            Step::Roll(_) | Step::Warp(_) => {}
            Step::Attach { contract, target, name } => {
                let idx = contract_index(built, contract).map_err(fail)?;
                if names.contains(name) {
                    return Err(fail(anyhow!("the name `{name}` is already taken")).into());
                }
                // The target may be created at run time (a proxy a factory makes).
                if !instances.iter().any(|(n, _)| n == target) && names.contains(target) {
                    return Err(fail(anyhow!("`{target}` is an account, not a contract instance")).into());
                }
                names.add(name, placeholder(instances.len()));
                instances.push((name.clone(), idx));
            }
            Step::Register(who) => {
                names.account(who).map_err(fail)?;
            }
            Step::From(who) => {
                names.account(who).map_err(fail)?;
                from = who.clone();
            }
            Step::Call { from: sender, target, text: call } => {
                names.account(sender.as_deref().unwrap_or(&from)).map_err(fail)?;
                let idx = match target {
                    Some(t) => match instances.iter().find(|(n, _)| n == t) {
                        Some((_, i)) => *i,
                        // Possibly created by a contract at run time.
                        None if !names.contains(t) => continue,
                        // A native link, called directly as the account.
                        None if built.unit.config.links.iter().any(|(n, l)| l.native.is_some() && n.to_lowercase() == *t) => continue,
                        None => return Err(fail(anyhow!("`{t}` is an account, not a contract instance")).into()),
                    },
                    None => instances.last().map(|(_, i)| *i).ok_or_else(|| fail(anyhow!("nothing deployed yet: add a `deploy` step first")))?,
                };
                let (plain, _) = abi::split_value(call).map_err(fail)?;
                if let Err(e) = encode_for(abis, idx, &plain, &names) {
                    // An argument naming an instance a contract creates
                    // (`f.use(child)`): it exists only at run time.
                    if created_name(&plain, &names) {
                        continue;
                    }
                    let cname = &built.contracts[idx].contract.name;
                    return Err(fail(e.context(format!("calling {cname}"))).into());
                }
            }
            Step::Permit { signer, args, .. } => {
                if !abi::ETH_ACCOUNTS.iter().any(|(n, _)| n == signer) {
                    let keyed: Vec<_> = abi::ETH_ACCOUNTS.iter().map(|(n, _)| *n).collect();
                    return Err(fail(anyhow!("`{signer}` has no Ethereum key; accounts that can sign: {}", keyed.join(", "))).into());
                }
                if abi::split_args(args).len() != 3 {
                    return Err(fail(anyhow!("permit takes (spender, value, deadline)")).into());
                }
            }
        }
    }
    Ok(())
}

/// The call's arguments name something that is neither an account, an
/// instance nor a literal: possibly an instance created at run time.
fn created_name(call: &str, names: &Names) -> bool {
    let Ok((_, args)) = abi::split_call(call) else { return false };
    args.iter().any(|a| {
        let a = a.trim();
        a.chars().next().is_some_and(|c| c.is_ascii_lowercase()) && a.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && !matches!(a, "true" | "false")
            && !names.contains(a)
    })
}

fn contract_index(built: &Built, c: &str) -> Result<usize> {
    built.contracts.iter().position(|u| u.contract.name == c).ok_or_else(|| {
        let have: Vec<&str> = built.contracts.iter().map(|u| u.contract.name.as_str()).collect();
        let hint = abi::suggest(c, have.iter().copied()).map(|s| format!("did you mean `{s}`? ")).unwrap_or_default();
        anyhow!("no deployable contract `{c}` in this file; {hint}available: {}", have.join(", "))
    })
}

/// The name a `deploy` without `as` gets: `token`, `token2`, ...
fn fresh(names: &Names, contract: &str) -> String {
    let base = contract.to_lowercase();
    let mut n = base.clone();
    let mut k = 2;
    while names.contains(&n) {
        n = format!("{base}{k}");
        k += 1;
    }
    n
}

fn placeholder(i: usize) -> Address {
    Address::from_word(U256::from(0xdead_0000_0000u64 + i as u64).into())
}

/// Encode against the instance's ABI, then (for proxies) any other ABI that
/// has the function, as the run does.
fn encode_for(abis: &[JsonAbi], idx: usize, text: &str, names: &Names) -> Result<()> {
    let own = abi::encode_call(&abis[idx], text, names);
    let Err(e) = own else { return Ok(()) };
    let name = abi::split_call(text)?.0;
    if abis[idx].functions.contains_key(name) {
        return Err(e);
    }
    for (i, other) in abis.iter().enumerate() {
        if i != idx && other.functions.contains_key(name) {
            return abi::encode_call(other, text, names).map(|_| ());
        }
    }
    Err(e)
}
