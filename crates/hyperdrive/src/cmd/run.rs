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
//! attach Impl at proxy as p                     call `proxy` with Impl's ABI
//! ```
//!
//! Accounts (alice, bob, carol, dave) and instance names are accepted
//! wherever an address is expected and are printed back as names.

use std::collections::HashMap;
use std::path::Path;

use alloy_dyn_abi::{DynSolValue, JsonAbiExt};
use alloy_json_abi::JsonAbi;
use alloy_primitives::{Address, U256};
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
    /// Record each call's resources and measure native baselines (`bench`).
    pub bench: bool,
    /// With `bench`: profile each call and keep its top functions by steps.
    pub profile: usize,
    /// Also run each call through its typed Starknet entry point (on a
    /// copy of the state) and check it against the `__evm_call` result:
    /// the same results as Serde felts, revert data and events.
    pub typed: bool,
}

/// One call's measured resources (for `hyperdrive bench`).
#[derive(Debug, Clone)]
pub struct CallCost {
    pub label: String,
    /// The call returned (did not revert).
    pub ok: bool,
    /// EVM gas of the same transaction (revm), intrinsic gas included.
    pub evm_gas: Option<u64>,
    pub usage: hd_cairo::Usage,
    pub calldata_felts: usize,
    pub event_keys: usize,
    pub event_data: usize,
    /// Top functions by steps (cold first call, contract code only), with `profile`.
    pub profile: Vec<(String, usize)>,
    /// The same call through its typed entry point (with `typed`).
    pub typed: Option<Box<CallCost>>,
}

#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub calls: usize,
    pub slots: usize,
    pub mismatches: usize,
    pub evm_gas: u64,
    pub cairo_steps: usize,
    /// AddMod/MulMod builtin instances (not counted in steps).
    pub mod_ops: usize,
    /// Per-call resources, with `bench`.
    pub costs: Vec<CallCost>,
    /// Native Cairo baselines measured in the same runner, with `bench`.
    pub native: Vec<CallCost>,
}

impl Stats {
    /// ", N mod-builtin ops" when circuits ran (their work is not in steps).
    pub fn mod_ops_note(&self) -> String {
        if self.mod_ops == 0 { String::new() } else { format!(" + {} AddMod/MulMod builtin ops", self.mod_ops) }
    }
}

// ---- steps -------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    /// `contract` None = the main contract.
    /// `at`: a fixed address (or a `[links]` name) to place the contract at.
    Deploy { contract: Option<String>, args: String, name: Option<String>, at: Option<String> },
    From(String),
    Call { from: Option<String>, target: Option<String>, text: String },
    /// `erin signs [inst.]permit(spender, value, deadline)`: an EIP-2612
    /// permit signed with the account's Ethereum key, submitted by the
    /// current sender.
    Permit { signer: String, target: Option<String>, args: String },
    /// `roll <n>`: the following calls run in block n on both engines.
    Roll(u64),
    /// `warp <t>`: the following calls run at block timestamp t on both engines.
    Warp(u64),
    /// `attach <Contract> at <instance> as <name>`: `name` is the instance's
    /// address called with Contract's ABI through `__evm_call` (a proxy
    /// that delegates to Contract).
    Attach { contract: String, target: String, name: String },
    /// `register <account>`: the account calls HdRegistry's
    /// `register_account()`, so contracts can pay it value (HD0112). Nothing
    /// happens on the EVM, where every address can receive value.
    Register(String),
}

fn is_ident(s: &str) -> bool {
    let mut c = s.chars();
    c.next().is_some_and(|f| f.is_ascii_alphabetic() || f == '_') && c.all(|x| x.is_ascii_alphanumeric() || x == '_' || x == '$')
}

pub fn parse_step(line: &str) -> Result<Step> {
    let line = line.trim();
    if let Some(rest) = line.strip_prefix("deploy ").or_else(|| (line == "deploy").then_some("")) {
        let rest = rest.trim();
        // `... at 0x.. | LINK`
        let (rest, at) = match rest.rsplit_once(" at ") {
            Some((b, a)) if is_ident(a.trim()) || a.trim().starts_with("0x") => (b.trim(), Some(a.trim().to_string())),
            _ => (rest, None),
        };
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
                    at,
                });
            }
        }
        return Ok(Step::Deploy { contract: None, args: body.to_string(), name, at });
    }
    if let Some(rest) = line.strip_prefix("attach ") {
        let bad = || anyhow!("`attach <Contract> at <instance> as <name>`, got `{line}`");
        let (c, rest) = rest.trim().split_once(" at ").ok_or_else(bad)?;
        let (t, n) = rest.trim().split_once(" as ").ok_or_else(bad)?;
        let (c, t, n) = (c.trim(), t.trim(), n.trim());
        if !(is_ident(c) && is_ident(t) && is_ident(n)) {
            return Err(bad());
        }
        return Ok(Step::Attach { contract: c.into(), target: t.into(), name: n.into() });
    }
    if let Some(n) = line.strip_prefix("roll ") {
        let n = n.trim().parse().map_err(|_| anyhow!("`roll <block number>`: `{}` is not a block number", n.trim()))?;
        return Ok(Step::Roll(n));
    }
    if let Some(t) = line.strip_prefix("warp ") {
        let t = t.trim().parse().map_err(|_| anyhow!("`warp <unix timestamp>`: `{}` is not a timestamp", t.trim()))?;
        return Ok(Step::Warp(t));
    }
    if let Some(who) = line.strip_prefix("register ")
        && !who.contains('(')
    {
        return Ok(Step::Register(who.trim().to_string()));
    }
    if let Some(who) = line.strip_prefix("from ") {
        return Ok(Step::From(who.trim().to_string()));
    }
    if let Some((signer, rest)) = line.split_once(" signs ") {
        let rest = rest.trim();
        let (target, call) = match rest.split_once('.') {
            Some((inst, c)) if is_ident(inst) => (Some(inst.to_string()), c),
            _ => (None, rest),
        };
        let args = call
            .strip_prefix("permit(")
            .and_then(|a| a.strip_suffix(')'))
            .ok_or_else(|| anyhow!("`{signer} signs` supports EIP-2612 permits: `{signer} signs token.permit(spender, value, deadline)`"))?;
        return Ok(Step::Permit { signer: signer.trim().to_string(), target, args: args.to_string() });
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

/// A Starknet-side failure (not an EVM revert) in words.
fn explain_failure(m: &str) -> String {
    if m.contains("hd_invalid") {
        "invalid() (the EVM's INVALID opcode: the call fails, as on the EVM)".into()
    } else if m.contains("Out of gas") || m.contains("out of gas") {
        format!("ran out of gas on Starknet ({m}); the local runner allows 4,000,000,000 gas per call")
    } else if m.starts_with("hd: ") {
        format!("the hyperdrive runtime stopped the call: {m}")
    } else {
        format!("Cairo panic: {m}")
    }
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
                ui::out(&l);
            }
        }
    }
}

// ---- engine ----------------------------------------------------------------

/// A call through its typed entry point (see `RunArgs::typed`).
struct TypedRun {
    entry: String,
    out: std::result::Result<Vec<Felt>, SnOutcome>,
    events: Vec<Ev>,
    cost: CallCost,
}

/// `contract_aliases = "starknet"`: where revm must create contracts so
/// that every 160-bit address agrees with the Starknet side, where a
/// contract is the low 160 bits of its Starknet address. Shared with revm's
/// create hook (hd_evm::CreateHook), which replays rt::create's choice of
/// Starknet address: deploy_syscall from the creator with salt
/// `next_salt()` (CREATE: a per-contract counter from 1) or
/// `poseidon(salt.low, salt.high, h.low, h.high)` (CREATE2, h = keccak256 of
/// the init code), constructor calldata `[-2, registry]`.
#[derive(Default)]
struct StarknetAliases {
    /// 160-bit address -> Starknet address of every contract so far.
    by_alias: HashMap<Address, Felt>,
    /// (EVM creation code, class hash) of each compiled contract.
    classes: Vec<(Vec<u8>, Felt)>,
    registry: Felt,
    /// rt::alias::next_salt's counter per creator (Starknet address).
    salts: HashMap<Felt, u64>,
    /// The address of the next creation transaction (a `deploy` step).
    top: Option<Address>,
}

/// 2^251 - 256: Starknet addresses are below it.
fn starknet_address(salt: Felt, class_hash: Felt, calldata: &[Felt], deployer: Felt) -> Felt {
    use starknet_types_core::felt::NonZeroFelt;
    use starknet_types_core::hash::{Pedersen, StarkHash};
    let prefix = Felt::from_bytes_be_slice(b"STARKNET_CONTRACT_ADDRESS");
    let bound = NonZeroFelt::try_from(Felt::from_hex_unchecked("0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00")).expect("nonzero");
    Pedersen::hash_array(&[prefix, deployer, salt, class_hash, Pedersen::hash_array(calldata)]).mod_floor(&bound)
}

fn low160(f: Felt) -> Address {
    Address::from_slice(&f.to_bytes_be()[12..])
}

impl StarknetAliases {
    /// The address revm gives the creation `r`: the low 160 bits of the
    /// Starknet address rt::create deploys it at. None (revm's own choice)
    /// where the Starknet side creates nothing: too small a balance, or an
    /// unknown creator or init code.
    fn place(&mut self, r: &hd_evm::CreateRequest) -> Option<Address> {
        if let Some(a) = self.top.take() {
            return Some(a);
        }
        let creator = *self.by_alias.get(&r.creator)?;
        let (_, class) = self.classes.iter().filter(|(c, _)| r.init_code.starts_with(c)).max_by_key(|(c, _)| c.len())?;
        let class = *class;
        let salt = match r.salt {
            Some(s) => {
                let h = U256::from_be_bytes(alloy_primitives::keccak256(&r.init_code).0);
                let half = |w: U256, hi: bool| Felt::from(if hi { (w >> 128usize).to::<u128>() } else { w.wrapping_to::<u128>() });
                <starknet_types_core::hash::Poseidon as starknet_types_core::hash::StarkHash>::hash_array(&[half(s, false), half(s, true), half(h, false), half(h, true)])
            }
            None => {
                if r.value > r.creator_balance {
                    return None;
                }
                let n = self.salts.entry(creator).or_insert(0);
                *n += 1;
                Felt::from(*n)
            }
        };
        let sn = starknet_address(salt, class, &[-Felt::ONE - Felt::ONE, self.registry], creator);
        let a = low160(sn);
        self.by_alias.insert(a, sn);
        Some(a)
    }
}

struct Instance {
    name: String,
    contract: usize,
    sn: Felt,
    /// 160-bit address: the Starknet alias, equal to the EVM address in diffs.
    alias: Address,
    evm: Option<Address>,
    /// Created by a contract (`new`), not by a `deploy` step.
    adopted: bool,
    /// An EIP-1167 clone (HdClone) of `contract`: it has only the
    /// `__evm_*` entry points, no typed ones.
    clone: bool,
}

struct Engine<'a> {
    built: &'a Built,
    abis: Vec<JsonAbi>,
    chain: Chain,
    evm: Option<Evm>,
    names: Names,
    instances: Vec<Instance>,
    /// Code-data contracts (HdClone kind 2, CodeDeployer) created so far:
    /// named `codedata`, `codedata2`, ... so steps can pass their address.
    code_data: Vec<Felt>,
    /// Deployments per deployer: the CREATE nonce on both engines.
    deploys: HashMap<Felt, u64>,
    from: String,
    quiet: bool,
    bench: bool,
    profile: usize,
    /// With `typed`: (Solidity signature, typed entry point) of each contract.
    typed: Option<Vec<Vec<(String, String)>>>,
    stats: Stats,
    /// With `contract_aliases = "starknet"` and `diff`: revm's creation addresses.
    placer: Option<std::rc::Rc<std::cell::RefCell<StarknetAliases>>>,
    /// Native links by (lowercase) link name: the Starknet contract and the
    /// Solidity interface of its adapter, for steps that call the native
    /// contract directly as an account (`frank: strk.approve(vault, 5)`).
    natives: Vec<(String, Felt, Option<JsonAbi>)>,
}

impl Engine<'_> {
    fn diff(&self) -> bool {
        self.evm.is_some()
    }

    /// Claimed Ethereum addresses are honoured (`[addresses] ethereum_accounts`).
    fn eth_accounts(&self) -> bool {
        self.built.unit.config.addresses.ethereum_accounts
    }

    /// The 160-bit address account `name` sends from, as the contract sees
    /// it: its claimed Ethereum address with `ethereum_accounts = true`,
    /// else the low 160 bits of its Starknet address (erin's Ethereum
    /// address is then just data: what her key signs for).
    fn sender_address(&self, name: &str) -> Result<Address> {
        match abi::ETH_ACCOUNTS.iter().find(|(n, _)| *n == name) {
            Some((_, sn)) if !self.eth_accounts() => Ok(hd_evm::address(*sn)),
            _ => self.names.get(name),
        }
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
            Obs::Fail(m) => format!("failed: {}", explain_failure(m)),
        }
    }

    /// Where a failed call stopped in the Solidity source (a traced re-run
    /// of the call on Starknet), as lines for its output block.
    fn locate(&mut self, idx: usize, who: Felt, to: Felt, calldata: &[u8], value: U256, o: &Obs) -> Vec<String> {
        let map = crate::srcmap::SrcMap::new(self.built);
        let t = std::time::Instant::now();
        let spin = ui::spinner("Tracing", "the failed call to find its Solidity source");
        let r = self.chain.trace_call(idx, who, to, calldata, value.to_be_bytes());
        drop(spin);
        crate::timings::record("locate reverts (traced re-run)", t.elapsed());
        let Ok(tr) = r else { return Vec::new() };
        map.describe(&tr, matches!(o, Obs::Revert(_)))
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

    /// The 160-bit address of an `at` target: a `[links]` name or a 0x literal.
    fn link_target(&self, at: &str) -> Result<Address> {
        if at.starts_with("0x") {
            return self.names.get(at);
        }
        let links = &self.built.unit.config.links;
        let l = links.get(at).ok_or_else(|| {
            let have: Vec<_> = links.keys().map(String::as_str).collect();
            anyhow!("no link `{at}` in hyperdrive.toml; links: {}", if have.is_empty() { "none".into() } else { have.join(", ") })
        })?;
        self.names.get(l.evm.trim())
    }

    /// `attach`: another name for an instance, called with `contract`'s
    /// ABI through `__evm_call` only (a proxy's class has no typed entry
    /// points of the implementation).
    fn attach(&mut self, contract: &str, target: &str, name: &str) -> Result<()> {
        let idx = self.built.contracts.iter().position(|u| u.contract.name == contract).ok_or_else(|| anyhow!("no deployable contract `{contract}` in this file"))?;
        let i = self.instances.iter().find(|i| i.name == target).ok_or_else(|| anyhow!("no instance `{target}`"))?;
        if self.names.contains(name) {
            bail!("`{name}` is already a name");
        }
        let (sn, alias, evm) = (i.sn, i.alias, i.evm);
        self.names.add(name, alias);
        self.instances.push(Instance { name: name.into(), contract: idx, sn, alias, evm, adopted: true, clone: true });
        Ok(())
    }

    fn deploy(&mut self, contract: Option<&str>, args: &str, name: Option<&str>, at: Option<&str>) -> Result<()> {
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
            None => self.fresh_name(&cname),
        };
        if self.names.contains(&name) {
            bail!("the name `{name}` is already taken");
        }
        let ctor = abi::constructor_args(&self.abis[idx], args, &self.names).with_context(|| format!("deploying {cname}"))?;
        let deployer = self.names.account(&self.from)?;
        let nonce = *self.deploys.get(&deployer).unwrap_or(&0);
        self.deploys.insert(deployer, nonce + 1);
        let at_addr = at.map(|a| self.link_target(a)).transpose()?;
        if let Some(a) = at_addr {
            self.chain.pin(deployer, a.0.0).with_context(|| format!("placing {cname} at {a}"))?;
        }

        let (sn, sn_events) = match self.chain.deploy(idx, deployer, nonce + 1, &ctor)? {
            Ok(x) => x,
            Err(o) => bail!("constructor of {cname} failed on Starknet: {}", self.describe(None, &sn_obs(&o))),
        };
        let alias = Address::from(self.chain.alias(sn)?);
        // A deployed library is what `linkersymbol("...:Name")` resolves to.
        self.chain.set_library(&cname, alias.0.0)?;
        let mut sn_events: Vec<Ev> = sn_events.iter().map(|e| sn_event(alias, e)).collect();
        let code = self.built.contracts[idx].contract.bytecode.clone();
        let evm_sender = self.sender_address(&self.from)?;
        if let Some(p) = &self.placer {
            let mut p = p.borrow_mut();
            p.top = Some(alias);
            p.by_alias.insert(alias, sn);
        }
        let evm_dep = match self.evm.as_mut() {
            Some(e) => {
                let from = evm_sender;
                e.set_nonce(from, nonce);
                match e.deploy(from, &code, &ctor)? {
                    Ok((a, logs)) => {
                        let a0 = a;
                        let a = match at_addr {
                            Some(t) if t != a => {
                                e.relocate(a, t)?;
                                t
                            }
                            _ => a,
                        };
                        // Constructor logs carry the creation address; report them at the final one.
                        let mut logs: Vec<_> = logs.iter().map(evm_event).map(|mut ev| {
                            if at_addr.is_some() && ev.emitter == a0 {
                                ev.emitter = a;
                            }
                            ev
                        }).collect();
                        logs.sort_by_key(|e| e.emitter);
                        Some((a, logs))
                    }
                    Err(o) => bail!("constructor of {cname} failed on the EVM: {}", self.describe(None, &evm_obs(&o))),
                }
            }
            None => None,
        };
        self.names.add(&name, alias);
        // Contracts the constructor created become instances; their events
        // (a child's constructor) count, grouped per emitter as for calls.
        self.instances.push(Instance { name: name.clone(), contract: idx, sn, alias, evm: evm_dep.as_ref().map(|(a, _)| *a), adopted: false, clone: false });
        let created = self.adopt_created()?;
        sn_events.extend(self.drain_sn()?);
        sn_events.sort_by_key(|e| e.emitter);

        let addr_ok = evm_dep.as_ref().is_none_or(|(a, _)| *a == alias);
        let ev_ok = evm_dep.as_ref().is_none_or(|(_, evs)| *evs == sn_events);
        let ok = addr_ok && ev_ok;
        self.stats.mismatches += usize::from(!ok);
        let head = format!(
            "{:<6} deploy {cname}({args}) as {name}{}  {}",
            self.from,
            at.map(|a| format!(" at {a}")).unwrap_or_default(),
            format!("{alias} / starknet {sn:#x}").if_supports_color(Stdout, |t| t.dimmed())
        );
        let mut b = Block::new(self.diff(), ok, head);
        if let (false, Some((a, _))) = (addr_ok, &evm_dep) {
            b.push(format!("address differs: evm {a} vs starknet alias {alias}"));
        }
        if let (false, Some((_, evs))) = (ev_ok, &evm_dep) {
            self.event_diff(&mut b, evs, &sn_events, alias);
        }
        for c in created {
            b.push(c);
        }
        for e in &sn_events {
            b.push(self.fmt_event(e, alias));
        }
        b.print(self.quiet);
        Ok(())
    }

    /// `pair`, `pair2`, ...: a free name for an instance of `contract`.
    fn fresh_name(&self, contract: &str) -> String {
        let base = contract.to_lowercase();
        let mut n = base.clone();
        let mut k = 2;
        while self.names.contains(&n) {
            n = format!("{base}{k}");
            k += 1;
        }
        n
    }

    /// Contracts created by contracts (`new Child(...)`) become named
    /// instances, so their storage and events are compared and scenarios
    /// can call them. Returns one display line per new instance.
    fn adopt_created(&mut self) -> Result<Vec<String>> {
        let mut lines = Vec::new();
        for (sn, alias, name_sel) in self.chain.registered()? {
            if self.instances.iter().any(|i| i.sn == sn) || self.code_data.contains(&sn) {
                continue;
            }
            // An EIP-1167 clone (HdClone, `__hd_name` 'hd.clone') runs its
            // implementation's code on its own storage: an instance of the
            // implementation's contract, named `<contract>clone`.
            let clone = name_sel == Felt::from_bytes_be_slice(b"hd.clone");
            let (idx, cname, base) = if clone {
                let r = self.chain.invoke(Felt::ZERO, sn, "__hd_clone", &[])?;
                let (Some(lo), Some(hi)) = (r.first(), r.get(1)) else { continue };
                // Code data (kind 2): bytes, no contract to call; only a name.
                if r.get(3) == Some(&Felt::from(2u8)) {
                    let name = self.fresh_name("codedata");
                    let alias = Address::from(alias);
                    self.names.add(&name, alias);
                    self.code_data.push(sn);
                    lines.push(format!("created code data as {name}  {}", format!("{alias} / starknet {sn:#x}").if_supports_color(Stdout, |t| t.dimmed())));
                    continue;
                }
                let mut w = [0u8; 32];
                w[..16].copy_from_slice(&u128::try_from(hi.to_biguint())?.to_be_bytes());
                w[16..].copy_from_slice(&u128::try_from(lo.to_biguint())?.to_be_bytes());
                let imp = Address::from_slice(&w[12..]);
                let Some(i) = self.instances.iter().find(|i| i.alias == imp) else { continue };
                let idx = i.contract;
                let cname = self.built.contracts[idx].contract.name.clone();
                (idx, cname.clone(), format!("{cname}clone"))
            } else {
                let Some(idx) = self.built.contracts.iter().position(|u| hd_cairo::selector(&u.contract.name) == name_sel) else {
                    continue;
                };
                let cname = self.built.contracts[idx].contract.name.clone();
                (idx, cname.clone(), cname)
            };
            let name = self.fresh_name(&base);
            let alias = Address::from(alias);
            self.names.add(&name, alias);
            lines.push(format!(
                "created {cname} as {name}  {}",
                format!("{alias} / starknet {sn:#x}").if_supports_color(Stdout, |t| t.dimmed())
            ));
            let evm = self.evm.is_some().then_some(alias);
            self.instances.push(Instance { name, contract: idx, sn, alias, evm, adopted: true, clone });
        }
        Ok(lines)
    }

    fn call(&mut self, from: Option<&str>, target: Option<&str>, text: &str) -> Result<()> {
        let sender = from.unwrap_or(&self.from).to_string();
        if let Some(t) = target
            && !self.instances.iter().any(|i| i.name == t)
            && let Some(n) = self.natives.iter().position(|(name, _, _)| name == t)
        {
            return self.native_call(&sender, n, text);
        }
        let inst = match target {
            Some(t) => self.instances.iter().position(|i| i.name == t).ok_or_else(|| {
                let have: Vec<_> = self.instances.iter().map(|i| i.name.as_str()).collect();
                anyhow!("no deployed instance `{t}`; deployed: {}", have.join(", "))
            })?,
            // The last contract a `deploy` step deployed.
            None => self.instances.iter().rposition(|i| !i.adopted).context("nothing deployed yet: add a `deploy` step first")?,
        };
        let (idx, sn_addr, alias, evm_addr) = {
            let i = &self.instances[inst];
            (i.contract, i.sn, i.alias, i.evm)
        };
        let (plain, value) = abi::split_value(text)?;
        let call = self.encode_for(idx, &plain)?;
        let who = self.names.account(&sender)?;
        // The EVM sender is the account as the contract sees it (sender_address).
        let evm_from = self.sender_address(&sender)?;
        self.stats.calls += 1;

        // Profiled first, on the state the call starts from, so it takes the call's path.
        let profile = if self.bench && self.profile > 0 {
            let mut p = self.chain.profile_call(idx, who, sn_addr, &call.calldata, value.to_be_bytes())?;
            p.truncate(self.profile);
            p
        } else {
            Vec::new()
        };
        // A clone has no typed entry points (HdClone is one shared class).
        let typed = if self.instances[inst].clone { None } else { self.typed_call(idx, who, sn_addr, alias, &call, value)? };
        let r = self.chain.call(who, sn_addr, &call.calldata, value.to_be_bytes())?;
        self.stats.cairo_steps += r.steps;
        self.stats.mod_ops += r.mod_ops;
        let created = self.adopt_created()?;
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

        let typed_diff = typed.as_ref().map(|t| self.typed_check(&call, &sn, &sn_events, t)).unwrap_or_default();
        self.stats.mismatches += usize::from(!typed_diff.is_empty());
        let mut evm_gas = None;
        let mut b = match (self.evm.as_mut(), evm_addr) {
            (Some(e), Some(ea)) => {
                // A reverted call rolls back rt::alias::next_salt's counters.
                let salts = self.placer.as_ref().map(|p| p.borrow().salts.clone());
                let er = e.call(evm_from, ea, &call.calldata, value)?;
                if let (Some(p), Some(saved), false) = (&self.placer, salts, matches!(er.outcome, hd_evm::Outcome::Success(_))) {
                    p.borrow_mut().salts = saved;
                }
                self.stats.evm_gas += er.gas_used;
                evm_gas = Some(er.gas_used);
                let ev = evm_obs(&er.outcome);
                let mut evm_events: Vec<Ev> = er.logs.iter().map(evm_event).collect();
                evm_events.sort_by_key(|e| e.emitter);
                let ok = same(&sn, &ev) && sn_events == evm_events;
                self.stats.mismatches += usize::from(!ok);
                let mut b = Block::new(true, ok && typed_diff.is_empty(), head);
                if !same(&sn, &ev) {
                    b.push(format!("evm:      {}", self.describe(Some(&call), &ev)));
                    b.push(format!("starknet: {shown}"));
                }
                if sn_events != evm_events {
                    self.event_diff(&mut b, &evm_events, &sn_events, alias);
                }
                b
            }
            _ => Block::new(false, typed_diff.is_empty(), head),
        };
        for l in typed_diff {
            b.push(l);
        }
        if self.bench {
            self.stats.costs.push(CallCost {
                profile,
                label: label.clone(),
                ok: matches!(sn, Obs::Ok(_)),
                evm_gas,
                usage: r.usage.clone(),
                // __evm_call(calldata: Span<felt252>[, value]): span length, byte length, 16-byte chunks.
                calldata_felts: 2 + call.calldata.len().div_ceil(16) + if value.is_zero() { 0 } else { 2 },
                event_keys: r.events.iter().map(|e| e.keys.len()).sum(),
                event_data: r.events.iter().map(|e| e.data.len()).sum(),
                typed: typed.map(|t| Box::new(t.cost)),
            });
        }
        if matches!(sn, Obs::Revert(_) | Obs::Fail(_)) && (!self.quiet || !b.ok) {
            for l in self.locate(idx, who, sn_addr, &call.calldata, value, &sn) {
                b.push(l);
            }
        }
        for c in created {
            b.push(c);
        }
        for e in &sn_events {
            b.push(self.fmt_event(e, alias));
        }
        b.print(self.quiet);
        Ok(())
    }

    /// The Starknet address a typed call passes as `ContractAddress` for the
    /// 160-bit address `a`: the instance or account with that alias, else
    /// `a` itself (alias_of maps an unregistered address to its low 160 bits).
    fn starknet_address(&self, a: Address) -> Felt {
        if let Some(i) = self.instances.iter().find(|i| i.alias == a) {
            return i.sn;
        }
        for (n, sn) in abi::all_accounts() {
            if self.sender_address(n).is_ok_and(|x| x == a) {
                return sn;
            }
        }
        Felt::from_bytes_be_slice(a.as_slice())
    }

    /// Run `call` through its typed entry point on a copy of the state
    /// (with `typed`; none for calls with value or without a typed entry).
    fn typed_call(&mut self, idx: usize, who: Felt, to: Felt, alias: Address, call: &Call, value: U256) -> Result<Option<TypedRun>> {
        let Some(entries) = &self.typed else { return Ok(None) };
        let sig = call.func.signature();
        let Some((_, entry)) = entries.get(idx).and_then(|e| e.iter().find(|(s, _)| *s == sig)) else { return Ok(None) };
        if !value.is_zero() {
            return Ok(None);
        }
        let entry = entry.clone();
        let args = crate::typed_abi::args(&call.func, &call.calldata, &|a| self.starknet_address(a))?;
        let snap = self.chain.snapshot();
        let (out, r) = self.chain.call_entry(who, to, &entry, &args)?;
        let mut events: Vec<Ev> = r.events.iter().map(|e| sn_event(alias, e)).collect();
        let mut others = self.drain_sn()?;
        // Contracts this call created (adopted only after the raw call, on
        // the state the copy is restored to): their events count too, as
        // they do for the raw call (a clone's `initialize`, a child's
        // constructor).
        for (sn, created, _) in self.chain.registered()? {
            if !self.instances.iter().any(|i| i.sn == sn) {
                for e in self.chain.drain_events(sn)? {
                    others.push(sn_event(Address::from(created), &e));
                }
            }
        }
        if out.is_ok() {
            events.extend(others);
        }
        events.sort_by_key(|e| e.emitter);
        self.chain.restore(&snap);
        let cost = CallCost {
            label: entry.clone(),
            ok: out.is_ok(),
            evm_gas: None,
            usage: r.usage,
            calldata_felts: args.len(),
            event_keys: r.events.iter().map(|e| e.keys.len()).sum(),
            event_data: r.events.iter().map(|e| e.data.len()).sum(),
            profile: Vec::new(),
            typed: None,
        };
        Ok(Some(TypedRun { entry, out, events, cost }))
    }

    /// Differences between a typed run and the raw call's outcome `raw`
    /// and events: one line each, empty if they agree.
    fn typed_check(&self, call: &Call, raw: &Obs, raw_events: &[Ev], t: &TypedRun) -> Vec<String> {
        let mut out = Vec::new();
        let hex = |fs: &[Felt]| fs.iter().map(|f| format!("{f:#x}")).collect::<Vec<_>>().join(", ");
        match (raw, &t.out) {
            (Obs::Ok(d), Ok(got)) => match crate::typed_abi::result(&call.func, d) {
                Ok(want) if want == *got => {}
                Ok(want) => out.push(format!("typed {}: returned [{}], expected [{}]", t.entry, hex(got), hex(&want))),
                // Return data that is not an encoding of the declared result
                // (assembly `return`): no typed result is defined for it.
                Err(_) => {}
            },
            (Obs::Ok(d), Err(_)) if crate::typed_abi::result(&call.func, d).is_err() => {}
            (Obs::Revert(d), Err(SnOutcome::Revert(g))) if d == g => {}
            (Obs::Fail(_), Err(SnOutcome::Failure(_))) => {}
            (_, got) => {
                let shown = match got {
                    Ok(fs) => format!("returned [{}]", hex(fs)),
                    Err(o) => self.describe(Some(call), &sn_obs(o)),
                };
                out.push(format!("typed {}: {shown}, but __evm_call {}", t.entry, self.describe(Some(call), raw)));
            }
        }
        if t.out.is_ok() && t.events != raw_events {
            out.push(format!("typed {}: events differ from __evm_call's ({} vs {})", t.entry, t.events.len(), raw_events.len()));
        }
        out
    }

    /// The runner's native Cairo ERC20 (HdValue): a read and a transfer
    /// between funded accounts, measured like the compiled calls.
    fn native_baselines(&mut self) -> Result<()> {
        let t = self.chain.value_token;
        let (alice, bob) = (self.names.account("alice")?, self.names.account("bob")?);
        let (_, u) = self.chain.invoke_measured(alice, t, "balance_of", &[alice])?;
        self.stats.native.push(CallCost { label: "native HdValue balance_of".into(), ok: true, evm_gas: None, usage: u, calldata_felts: 1, event_keys: 0, event_data: 0, profile: Vec::new(), typed: None });
        let (_, u) = self.chain.invoke_measured(alice, t, "transfer", &[bob, Felt::from(7u64), Felt::ZERO])?;
        self.stats.native.push(CallCost { label: "native HdValue transfer (no event)".into(), ok: true, evm_gas: None, usage: u, calldata_felts: 3, event_keys: 0, event_data: 0, profile: Vec::new(), typed: None });
        Ok(())
    }

    /// A step on a native link (`frank: strk.approve(vault, 5)`): the
    /// account calls the native contract's snake_case entry point directly,
    /// as a wallet would, with the arguments of the link's interface in
    /// Cairo form (uint256 as two felts, addresses as the Starknet address
    /// of the instance or account with that alias). No EVM twin: shown, not
    /// compared.
    fn native_call(&mut self, sender: &str, n: usize, text: &str) -> Result<()> {
        let (link, target, iface) = self.natives[n].clone();
        let iface = iface.with_context(|| format!("link {link} has no adapter interface to call it with"))?;
        let call = abi::encode_call(&iface, text, &self.names)?;
        let vals = call.func.abi_decode_input(&call.calldata[4..]).map_err(|e| anyhow!("{e}"))?;
        let mut felts = Vec::new();
        for v in &vals {
            match v {
                DynSolValue::Address(a) => felts.push(self.starknet_address(*a)),
                DynSolValue::Uint(u, 256) => {
                    felts.push(Felt::from((*u & U256::from(u128::MAX)).to::<u128>()));
                    felts.push(Felt::from((*u >> 128usize).to::<u128>()));
                }
                DynSolValue::Uint(u, _) => felts.push(Felt::from(u.to::<u128>())),
                DynSolValue::Bool(b) => felts.push(Felt::from(u8::from(*b))),
                other => bail!("{link}: argument {other:?} has no Cairo form here (uintN, bool, address)"),
            }
        }
        let who = self.names.account(sender)?;
        let entry = hd_lower::adapter::snake(&call.func.name);
        let shown = match self.chain.invoke(who, target, &entry, &felts) {
            Ok(out) => format!("({})", out.iter().map(|f| f.to_biguint().to_string()).collect::<Vec<_>>().join(", ")),
            Err(e) => format!("failed: {e:#}"),
        };
        self.stats.calls += 1;
        Block::new(false, true, format!("{sender:<6} {link}.{text:<23} {shown}  (native {entry})")).print(self.quiet);
        Ok(())
    }

    /// Index of instance `target`, or of the last contract a `deploy` step deployed.
    fn instance(&self, target: Option<&str>) -> Result<usize> {
        match target {
            Some(t) => self.instances.iter().position(|i| i.name == t).ok_or_else(|| {
                let have: Vec<_> = self.instances.iter().map(|i| i.name.as_str()).collect();
                anyhow!("no deployed instance `{t}`; deployed: {}", have.join(", "))
            }),
            None => self.instances.iter().rposition(|i| !i.adopted).context("nothing deployed yet: add a `deploy` step first"),
        }
    }

    /// Read a view function on Starknet (not shown, not compared).
    fn view(&mut self, inst: usize, text: &str) -> Result<Vec<u8>> {
        let call = self.encode_for(self.instances[inst].contract, text)?;
        let sn = self.instances[inst].sn;
        match self.chain.call(Felt::ZERO, sn, &call.calldata, [0; 32])?.outcome {
            SnOutcome::Success(d) => Ok(d),
            o => bail!("{text} failed: {o:?}"),
        }
    }

    /// Sign an EIP-2612 permit with `signer`'s Ethereum key and submit it
    /// from the current sender: `permit(owner, spender, value, deadline, v, r, s)`.
    fn permit(&mut self, signer: &str, target: Option<&str>, args: &str) -> Result<()> {
        if !abi::ETH_ACCOUNTS.iter().any(|(n, _)| *n == signer) {
            let keyed: Vec<_> = abi::ETH_ACCOUNTS.iter().map(|(n, _)| *n).collect();
            bail!("`{signer}` has no Ethereum key; accounts that can sign: {}", keyed.join(", "));
        }
        let parts = abi::split_args(args);
        let [spender, value, deadline] = parts.as_slice() else { bail!("permit takes (spender, value, deadline)") };
        let inst = self.instance(target)?;
        let owner = self.names.get(signer)?;
        let word = |b: &[u8]| -> Result<[u8; 32]> { b.get(..32).and_then(|w| w.try_into().ok()).context("short return data") };
        let nonce = word(&self.view(inst, &format!("nonces({signer})"))?)?;
        let domain = word(&self.view(inst, "DOMAIN_SEPARATOR()")?)?;
        let num = |s: &str| U256::from_str_radix(s.trim(), 10).map_err(|_| anyhow!("`{s}` is not a decimal number"));
        let mut enc = Vec::new();
        enc.extend_from_slice(alloy_primitives::keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)").as_slice());
        enc.extend_from_slice(&owner.into_word().0);
        enc.extend_from_slice(&self.names.get(spender)?.into_word().0);
        enc.extend_from_slice(&num(value)?.to_be_bytes::<32>());
        enc.extend_from_slice(&nonce);
        enc.extend_from_slice(&num(deadline)?.to_be_bytes::<32>());
        let mut msg = vec![0x19, 0x01];
        msg.extend_from_slice(&domain);
        msg.extend_from_slice(alloy_primitives::keccak256(&enc).as_slice());
        let digest = alloy_primitives::keccak256(&msg);
        let (sig, rec) = abi::eth_key(signer).sign_prehash_recoverable(digest.as_slice()).context("signing")?;
        let (r, s) = sig.split_bytes();
        let v = 27 + u8::from(rec.is_y_odd());
        let text = format!("permit({signer}, {spender}, {value}, {deadline}, {v}, 0x{}, 0x{})", abi::hex(&r), abi::hex(&s));
        let name = self.instances[inst].name.clone();
        self.call(None, Some(&name), &text)
    }

    /// Encode a call against the instance's ABI; a function it does not
    /// have is looked up in the other contracts' ABIs, so calls through a
    /// proxy (`proxy.bump(1)`) use the implementation's ABI.
    fn encode_for(&self, idx: usize, text: &str) -> Result<Call> {
        let own = abi::encode_call(&self.abis[idx], text, &self.names);
        let Err(e) = own else { return own };
        let name = abi::split_call(text)?.0;
        if self.abis[idx].functions.contains_key(name) {
            return Err(e);
        }
        for (i, other) in self.abis.iter().enumerate() {
            if i != idx && other.functions.contains_key(name) {
                return abi::encode_call(other, text, &self.names);
            }
        }
        Err(e)
    }

    /// Every account and instance holds the same value on both chains.
    fn compare_balances(&mut self) -> Result<()> {
        let Some(e) = self.evm.as_ref() else { return Ok(()) };
        let mut who: Vec<(String, Felt, Address)> = Vec::new();
        for (n, sn) in abi::all_accounts() {
            who.push((n.to_string(), sn, self.sender_address(n)?));
        }
        // Without claims an Ethereum-key account's Ethereum address is an
        // address of its own (value sent to it stays there on both chains).
        if !self.eth_accounts() {
            for (n, _) in abi::ETH_ACCOUNTS {
                let a = self.names.get(n)?;
                who.push((format!("{n}'s Ethereum address"), Felt::from_bytes_be_slice(a.as_slice()), a));
            }
        }
        for i in &self.instances {
            if let Some(ea) = i.evm {
                who.push((i.name.clone(), i.sn, ea));
            }
        }
        for (name, sn, ea) in who {
            let want = e.balance(ea).to_be_bytes::<32>();
            let got = self.chain.balance(sn)?;
            if want != got {
                self.stats.mismatches += 1;
                ui::out(&format!(
                    "{} {name} balance: evm {} vs starknet {}",
                    "x".if_supports_color(Stdout, |t| t.red().bold().to_string()),
                    U256::from_be_bytes(want),
                    U256::from_be_bytes(got)
                ));
            }
        }
        Ok(())
    }

    /// Every slot the EVM run touched must hold the same value on Starknet.
    fn compare_storage(&mut self) -> Result<()> {
        self.compare_balances()?;
        let Some(e) = self.evm.as_ref() else { return Ok(()) };
        // `bench` builds carry no slot trace (it would change what is
        // priced), so Poseidon slots cannot be mapped back: `hyperdrive
        // test` and `diff` compare storage for those contracts.
        if self.bench && self.built.any_poseidon {
            return Ok(());
        }
        // Poseidon storage slots (HD0123) are compared at the slot the EVM
        // computed with keccak256, renamed (crate::slotmap). The map is per
        // contract: a contract built with keccak256 slots keeps the EVM slot
        // even when another contract renamed the same keccak256 slot.
        for i in &self.instances {
            let Some(ea) = i.evm else { continue };
            let own: Vec<_> = self.chain.slot_trace.iter().filter(|(a, _)| *a == i.sn).map(|(_, r)| r.clone()).collect();
            let map = crate::slotmap::SlotMap::new(&own)?;
            for slot in e.storage_slots(ea) {
                self.stats.slots += 1;
                let want = e.sload(ea, slot)?;
                let sn_slot = map.starknet_slot(U256::from_be_bytes(slot)).to_be_bytes::<32>();
                let got = self.chain.sload(i.sn, sn_slot)?;
                if want != got {
                    self.stats.mismatches += 1;
                    ui::out(&format!(
                        "{} {} storage slot 0x{}: evm 0x{} vs starknet 0x{}",
                        "x".if_supports_color(Stdout, |t| t.red().bold().to_string()),
                        i.name,
                        abi::hex(&slot),
                        abi::hex(&want),
                        abi::hex(&got)
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Execute the steps; with `diff`, also on revm, comparing everything observable.
pub fn execute(file: &Path, opts: &Options, args: &RunArgs) -> Result<Stats> {
    let steps = crate::validate::parse(args.steps, args.ctor_args)?;
    // `quiet` runs (test, bench) only read the in-memory project.
    let built = pipeline::lower_to(file, opts, true, true, !args.quiet, args.diff && !args.bench)?;
    if let (true, Some(why)) = (args.diff, &built.unit.evm_code_skipped) {
        bail!(
            "solc {} could not generate EVM code for this file ({why}), so there is nothing to run on revm; hyperdrive compiled the Yul, so `run` and `build` work, `diff` and `test` do not",
            opts.solc
        );
    }
    let abis = built
        .contracts
        .iter()
        .map(|u| serde_json::from_value(u.contract.abi.clone()).with_context(|| format!("reading the ABI of {}", u.contract.name)))
        .collect::<Result<Vec<JsonAbi>>>()?;
    // Before the (slow) Cairo compile: every step must make sense.
    crate::validate::check(&built, &abis, &steps, args.from)?;
    let compiled = pipeline::compile_for_run(&built)?;
    if !args.quiet {
        eprintln!();
    }
    let mut eng = Engine {
        built: &built,
        abis,
        chain: {
            let _spin = ui::spinner("Starting", "local Starknet (CASM, registry, value token, precompiles)");
            crate::timings::time("runner setup (CASM + infra deploy)", || Chain::new(compiled))?
        },
        evm: args.diff.then(Evm::new),
        names: Names::default(),
        instances: Vec::new(),
        code_data: Vec::new(),
        deploys: HashMap::new(),
        from: args.from.to_string(),
        quiet: args.quiet,
        bench: args.bench,
        profile: args.profile,
        typed: args.typed.then(|| built.contracts.iter().map(|u| if u.config.abi.typed { crate::typed_abi::entries(&u.contract.abi) } else { Vec::new() }).collect()),
        stats: Stats::default(),
        placer: None,
        natives: Vec::new(),
    };
    // Linked libraries: on revm, the library's code at the address that
    // stands for its class (hd_lower::link), as solc's linker would have
    // it; on Starknet the class is all there is.
    if let Some(e) = eng.evm.as_mut() {
        for l in &built.libraries {
            let (file, name) = l.fq.rsplit_once(':').unwrap_or(("", &l.fq));
            let c = built.unit.deployable.iter().find(|c| c.name == name && c.file == file).with_context(|| format!("no EVM code for library {}", l.fq))?;
            let deployer = hd_evm::address(0x11b);
            match e.deploy(deployer, &c.bytecode, &[])? {
                Ok((a, _)) => e.relocate(a, Address::from(l.alias))?,
                Err(o) => bail!("deploying library {} on revm failed: {o:?}", l.fq),
            }
        }
    }
    // Contracts are the low 160 bits of their Starknet address: revm
    // creates them there too, so every address agrees on both chains.
    if built.unit.config.addresses.starknet_aliases() {
        if let Some(e) = eng.evm.as_mut() {
            let classes = built.contracts.iter().zip(&eng.chain.classes).map(|(u, c)| (u.contract.bytecode.clone(), *c)).collect();
            let placer = std::rc::Rc::new(std::cell::RefCell::new(StarknetAliases { classes, registry: eng.chain.registry, ..Default::default() }));
            let hook = placer.clone();
            e.set_create_hook(Box::new(move |r| hook.borrow_mut().place(r)));
            eng.placer = Some(placer);
        }
    }
    // `new Name(...)` deploys the compiled class of Name.
    for (i, u) in built.contracts.iter().enumerate() {
        eng.chain.declare(&u.contract.name, i)?;
    }
    // Native links: point the alias at the Starknet contract (the local
    // runner knows `$value_token`), through its adapter if there is one.
    for (link, l) in &built.unit.config.links {
        let Some(native) = &l.native else { continue };
        if args.diff && built.report.findings.iter().any(|f| f.link.as_deref() == Some(link.as_str())) {
            bail!("link {link} is a native Cairo contract with no EVM twin, so `diff` and `test` cannot compare calls to it; use `hyperdrive run`");
        }
        let target = match native.as_str() {
            "$value_token" => eng.chain.value_token,
            n => Felt::from_hex(n).map_err(|_| anyhow!("link {link}: native must be a 0x Starknet address or $value_token"))?,
        };
        let alias = eng.names.get(l.evm.trim())?;
        eng.chain.link(alias.0.0, target)?;
        if let Some((_, idx)) = built.adapters.iter().find(|(n, _)| n == link) {
            eng.chain.set_adapter(alias.0.0, *idx)?;
        }
        eng.names.add(&link.to_lowercase(), alias);
        let iface = l.adapter.as_ref().and_then(|i| built.unit.abis.get(i)).and_then(|v| serde_json::from_value::<JsonAbi>(v.clone()).ok());
        eng.natives.push((link.to_lowercase(), target, iface));
    }
    // Every test account starts with FUNDING value on both chains.
    for (name, sn) in abi::all_accounts() {
        // An account is a deployed contract on Starknet: adapters check
        // that an address they pay has a class (rt::alias::resolve_account).
        eng.chain.place_account(sn)?;
        eng.chain.mint(sn, U256::from(abi::FUNDING).to_be_bytes())?;
        let a = eng.sender_address(name)?;
        if let Some(e) = eng.evm.as_mut() {
            e.set_balance(a, U256::from(abi::FUNDING));
        }
    }
    // Ethereum-key accounts claim their Ethereum address as alias (contracts
    // built without `ethereum_accounts` ignore the claim).
    for (name, sn) in abi::ETH_ACCOUNTS {
        let key = abi::eth_key(name);
        let (r, s, y) = abi::sign_claim(&key, *sn);
        eng.chain.claim(Felt::from(*sn), abi::eth_address(&key).0.0, r, s, y).with_context(|| format!("registering {name}"))?;
    }
    let exec_start = std::time::Instant::now();
    for (_, _, step) in steps {
        match step {
            Step::Deploy { contract, args, name, at } => eng.deploy(contract.as_deref(), &args, name.as_deref(), at.as_deref())?,
            Step::From(who) => {
                eng.names.account(&who)?;
                eng.from = who;
            }
            Step::Call { from, target, text } => eng.call(from.as_deref(), target.as_deref(), &text)?,
            Step::Permit { signer, target, args } => eng.permit(&signer, target.as_deref(), &args)?,
            Step::Attach { contract, target, name } => eng.attach(&contract, &target, &name)?,
            Step::Register(who) => {
                let sn = eng.names.account(&who)?;
                let shown = match eng.chain.register_account(sn) {
                    Ok(()) => "registered".to_string(),
                    Err(e) => format!("refused: {e:#}"),
                };
                Block::new(false, true, format!("{who:<6} {:<28} {shown}", "register_account()")).print(eng.quiet);
            }
            Step::Roll(n) => {
                eng.chain.number = n;
                if let Some(e) = eng.evm.as_mut() {
                    e.number = n;
                }
            }
            Step::Warp(t) => {
                eng.chain.timestamp = t;
                if let Some(e) = eng.evm.as_mut() {
                    e.timestamp = t;
                }
            }
        }
    }
    eng.compare_storage()?;
    crate::timings::record("execute steps", exec_start.elapsed());
    if args.bench {
        eng.native_baselines()?;
    }
    Ok(eng.stats)
}

/// `hyperdrive run` / `hyperdrive diff`. Returns false on any mismatch.
pub fn run(file: &Path, opts: &Options, args: RunArgs) -> Result<bool> {
    let s = execute(file, opts, &args)?;
    eprintln!();
    if args.diff {
        let summary = format!(
            "{} calls, {} storage slots compared, {} mismatch(es). EVM gas {}, Cairo steps {}{}",
            s.calls,
            s.slots,
            s.mismatches,
            s.evm_gas,
            s.cairo_steps,
            s.mod_ops_note()
        );
        if s.mismatches == 0 {
            ui::ok(&format!("identical behaviour: {summary}"));
        } else {
            ui::error(&summary);
        }
    } else {
        ui::ok(&format!("{} calls, {} Cairo steps{}", s.calls, s.cairo_steps, s.mod_ops_note()));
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
            Step::Deploy { contract: Some("Token".into()), args: "\"a\", 1".into(), name: Some("t".into()), at: None }
        );
        assert_eq!(parse_step("deploy 5").unwrap(), Step::Deploy { contract: None, args: "5".into(), name: None, at: None });
        assert_eq!(parse_step("deploy").unwrap(), Step::Deploy { contract: None, args: "".into(), name: None, at: None });
        assert_eq!(
            parse_step("deploy PriceFeed(5) as feed at FEED").unwrap(),
            Step::Deploy { contract: Some("PriceFeed".into()), args: "5".into(), name: Some("feed".into()), at: Some("FEED".into()) }
        );
        assert_eq!(parse_step("from bob").unwrap(), Step::From("bob".into()));
        assert_eq!(parse_step("register frank").unwrap(), Step::Register("frank".into()));
        assert_eq!(parse_step("roll 300").unwrap(), Step::Roll(300));
        assert!(parse_step("roll x").is_err());
        assert_eq!(parse_step("warp 1700000600").unwrap(), Step::Warp(1_700_000_600));
        assert!(parse_step("warp soon").is_err());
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
