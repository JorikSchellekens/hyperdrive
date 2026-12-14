//! `hyperdrive deploy`, `call` and `invoke`: a compiled contract on a
//! Starknet network.
//!
//! `deploy` does what `build` prints as hints: once per network it deploys
//! the HdRegistry, sets its value token and declares and registers the
//! precompile classes (each step skipped when the chain already has it);
//! then it declares the contract's classes (part classes of a split
//! contract first) and deploys it with the Solidity constructor arguments.
//! Native links (`[links] X = { native = "0x...", adapter = "IFace" }`) are
//! set up in the deployment's transaction: the adapter class is declared,
//! and the registry's `link` and `set_adapter` are called (as its admin)
//! unless it already resolves the alias that way.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use alloy_json_abi::JsonAbi;
use alloy_primitives::{Address, U256};
use anyhow::{Context, Result, anyhow, bail};
use starknet_rust::accounts::Account;
use starknet_rust::contract::{ContractFactory, UdcSelector};
use starknet_rust::core::types::contract::SierraClass;
use starknet_rust::core::types::{Call, ExecuteInvocation, Felt, FunctionInvocation, TransactionTrace};
use starknet_rust::core::utils::{cairo_short_string_to_felt, get_selector_from_name};

use crate::abi::{self, Names};
use crate::net::{self, Acct, AccountSpec, Client, Net, State};
use crate::project::Options;
use crate::ui;

pub struct DeployArgs<'a> {
    pub network: &'a str,
    pub account: AccountSpec<'a>,
    /// Constructor arguments in Solidity syntax.
    pub args: &'a str,
    pub dry_run: bool,
    /// `eth`, `strk`, `none` or an ERC20 address: msg.value's token on a new registry.
    pub value_token: &'a str,
    pub salt: Option<&'a str>,
    /// A call made on the new contract in the deployment's transaction
    /// (`initialize(...)`), in Solidity syntax.
    pub init: Option<&'a str>,
    /// Print a JSON summary (steps and fees) on stdout.
    pub json: bool,
}

/// `$deployer` in constructor arguments and calls: the deploying account.
pub const DEPLOYER: &str = "$deployer";

/// `text` with `$deployer` replaced by `account` (a Starknet address, mapped
/// to the EVM address the contract sees like any other).
pub(crate) fn with_deployer(text: &str, account: Felt) -> String {
    text.replace(DEPLOYER, &hexf(account))
}

/// For checks before the account is known: `$deployer` as some EVM address.
fn with_placeholder(text: &str) -> String {
    text.replace(DEPLOYER, "0x0000000000000000000000000000000000000001")
}

pub(crate) fn runtime() -> Result<tokio::runtime::Runtime> {
    Ok(tokio::runtime::Builder::new_current_thread().enable_all().build()?)
}

fn read(p: &Path) -> Result<String> {
    std::fs::read_to_string(p).with_context(|| format!("reading {}", p.display()))
}

pub(crate) fn hexf(f: Felt) -> String {
    format!("{f:#066x}")
}

/// Fees of the transactions sent, and plan lines of a dry run.
#[derive(Default)]
pub(crate) struct Ledger {
    pub(crate) dry: bool,
    /// Sum of fees paid or estimated, in FRI (STRK) or WEI.
    pub(crate) total: u128,
    pub(crate) sent: usize,
    /// Every step, for `deploy --json`: `{scope, step, label, class_hash?,
    /// status, fee}` (fee in FRI, null when unknown).
    pub(crate) items: Vec<serde_json::Value>,
    /// `network` (registry, precompiles: once per network) or `contract`.
    pub(crate) scope: &'static str,
}

impl Ledger {
    fn paid(&mut self, r: &starknet_rust::core::types::TransactionReceipt) -> String {
        self.sent += 1;
        let f = net::fee(r);
        if let Ok(v) = u128::try_from(fee_amount(r).to_biguint()) {
            self.total += v;
        }
        f
    }

    /// Record a step; `fee` counts toward the total.
    pub(crate) fn item(&mut self, step: &str, label: &str, class_hash: Option<Felt>, status: &str, fee: Option<u128>) {
        self.items.push(serde_json::json!({
            "scope": if self.scope.is_empty() { "network" } else { self.scope },
            "step": step,
            "label": label,
            "class_hash": class_hash.map(hexf),
            "status": status,
            "fee": fee.map(|f| f.to_string()),
        }));
    }

    /// Sum of the recorded fees of one scope, in FRI.
    fn scope_total(&self, scope: &str) -> u128 {
        self.items.iter().filter(|i| i["scope"] == scope).filter_map(|i| i["fee"].as_str()?.parse::<u128>().ok()).sum()
    }
}

fn fee_amount(r: &starknet_rust::core::types::TransactionReceipt) -> Felt {
    use starknet_rust::core::types::TransactionReceipt as R;
    match r {
        R::Invoke(r) => r.actual_fee.amount,
        R::Declare(r) => r.actual_fee.amount,
        R::Deploy(r) => r.actual_fee.amount,
        R::DeployAccount(r) => r.actual_fee.amount,
        R::L1Handler(r) => r.actual_fee.amount,
    }
}

pub(crate) fn strk(v: u128) -> String {
    format!("{} STRK", net::decimals(Felt::from(v)))
}

/// An account error, with an EVM revert decoded when there is one.
pub(crate) fn tx_error(what: &str, e: impl std::fmt::Debug) -> anyhow::Error {
    let msg = format!("{e:?}");
    anyhow!("{what} failed: {}", net::explain_revert(&msg, &[]))
}

/// Class hash of a Sierra class file, as `declare` sends it.
pub(crate) fn class_hash_of(sierra: &Path) -> Result<Felt> {
    let class: SierraClass = serde_json::from_str(&read(sierra)?).with_context(|| format!("parsing {}", sierra.display()))?;
    Ok(class.flatten().map_err(|e| anyhow!("{e}"))?.class_hash())
}

/// Declare a class unless the network has it. Returns its class hash.
pub(crate) async fn declare(acct: &Acct, client: &Client, sierra: &Path, casm: &Path, label: &str, ledger: &mut Ledger) -> Result<Felt> {
    let class: SierraClass = serde_json::from_str(&read(sierra)?).with_context(|| format!("parsing {}", sierra.display()))?;
    let flat = class.flatten().map_err(|e| anyhow!("{e}"))?;
    let hash = flat.class_hash();
    if net::declared(client, hash).await? {
        ui::row("class", label, &format!("{} (already declared)", hexf(hash)));
        ledger.item("declare", label, Some(hash), "already declared", Some(0));
        return Ok(hash);
    }
    let (blake, poseidon) = hd_cairo::class_hash::compiled_class_hashes(&read(casm)?)?;
    let flat = Arc::new(flat);
    if ledger.dry {
        match acct.declare_v3(flat.clone(), blake).estimate_fee().await {
            Ok(e) => {
                ledger.total += e.overall_fee;
                ledger.item("declare", label, Some(hash), "estimated", Some(e.overall_fee));
                ui::row("declare", label, &format!("{} (estimated fee {})", hexf(hash), strk(e.overall_fee)));
            }
            Err(e) => {
                let why = net::explain_revert(&format!("{e:?}"), &[]);
                ledger.item("declare", label, Some(hash), &format!("estimate failed: {why}"), None);
                ui::row("declare", label, &format!("{} (fee estimate failed: {why})", hexf(hash)));
            }
        }
        return Ok(hash);
    }
    // Starknet v0.14.1 commits declares to the Blake2s CASM hash; older
    // networks to the Poseidon one.
    let sent = match net::retry_stale(|| async { acct.declare_v3(flat.clone(), blake).send().await }).await {
        Ok(r) => r,
        Err(e) if format!("{e:?}").to_lowercase().contains("compiled class hash") => {
            net::retry_stale(|| async { acct.declare_v3(flat.clone(), poseidon).send().await }).await.map_err(|e| tx_error(&format!("declaring {label}"), e))?
        }
        // A send that timed out at the RPC may still have landed.
        Err(e) if format!("{e:?}").contains("already declared") => {
            ui::row("class", label, &format!("{} (already declared)", hexf(hash)));
            ledger.item("declare", label, Some(hash), "already declared", Some(0));
            return Ok(hash);
        }
        // drpc's free plan answers "Request timeout" on large declares that
        // often land anyway: poll for the class before calling it a failure.
        Err(e) if format!("{e:?}").contains("Request timeout") => {
            for _ in 0..36 {
                tokio::time::sleep(std::time::Duration::from_secs(5)).await;
                if net::declared(client, hash).await.unwrap_or(false) {
                    ui::row("declare", label, &format!("{} (landed after an RPC timeout; fee in the account history)", hexf(hash)));
                    ledger.item("declare", label, Some(hash), "sent", None);
                    return Ok(hash);
                }
            }
            return Err(tx_error(&format!("declaring {label}"), e));
        }
        Err(e) => return Err(tx_error(&format!("declaring {label}"), e)),
    };
    let r = net::wait(client, sent.transaction_hash).await?;
    let fee = ledger.paid(&r.receipt);
    ledger.item("declare", label, Some(hash), "sent", u128::try_from(fee_amount(&r.receipt).to_biguint()).ok());
    ui::row("declare", label, &format!("{} (fee {fee})", hexf(hash)));
    Ok(hash)
}

/// Send `calls` from the account and wait. Returns the receipt.
pub(crate) async fn execute(acct: &Acct, client: &Client, calls: Vec<Call>, what: &str, ledger: &mut Ledger) -> Result<Option<starknet_rust::core::types::TransactionReceiptWithBlockInfo>> {
    if ledger.dry {
        match acct.execute_v3(calls).estimate_fee().await {
            Ok(e) => {
                ledger.total += e.overall_fee;
                ledger.item("invoke", what, None, "estimated", Some(e.overall_fee));
                ui::row("invoke", what, &format!("estimated fee {}", strk(e.overall_fee)));
            }
            Err(e) => {
                let why = net::explain_revert(&format!("{e:?}"), &[]);
                ledger.item("invoke", what, None, &format!("estimate failed: {why}"), None);
                ui::row("invoke", what, &format!("fee estimate failed: {why}"));
            }
        }
        return Ok(None);
    }
    let sent = net::retry_stale(|| async { acct.execute_v3(calls.clone()).send().await }).await.map_err(|e| tx_error(what, e))?;
    let r = net::wait(client, sent.transaction_hash).await?;
    let fee = ledger.paid(&r.receipt);
    ledger.item("invoke", what, None, "sent", u128::try_from(fee_amount(&r.receipt).to_biguint()).ok());
    ui::row("invoke", what, &format!("tx {} (fee {fee})", hexf(sent.transaction_hash)));
    Ok(Some(r))
}

fn u256_of(ret: &[Felt]) -> Result<U256> {
    let [low, high, ..] = ret else { bail!("expected a u256 result") };
    let (l, h): (u128, u128) = (low.to_biguint().try_into().map_err(|_| anyhow!("bad u256"))?, high.to_biguint().try_into().map_err(|_| anyhow!("bad u256"))?);
    Ok((U256::from(h) << 128) | U256::from(l))
}

/// The registry on this network: the recorded one if the chain has it, else
/// a new one. Sets its value token when unset.
async fn registry(acct: &Acct, client: &Client, net: &Net, state: &mut State, out: &Path, token: Option<Felt>, ledger: &mut Ledger) -> Result<Option<Felt>> {
    let class = declare(acct, client, &out.join("HdRegistry.contract_class.json"), &out.join("HdRegistry.compiled_contract_class.json"), "HdRegistry", ledger).await?;
    let recorded = state.networks.get(&net.key).and_then(|n| n.registry.clone()).and_then(|r| Felt::from_hex(&r).ok());
    let mut reg = None;
    if let Some(r) = recorded {
        match net::class_at(client, r).await? {
            Some(c) => {
                let note = if c == class { String::new() } else { format!(" (class {} differs from this build's: contracts built now may need entry points it lacks, such as register_with, contract_alias_of and resolve_with; drop the registry from ~/.hyperdrive/networks.toml to deploy a new one)", hexf(c)) };
                ui::row("registry", "HdRegistry", &format!("{}{note}", hexf(r)));
                reg = Some(r);
            }
            None => ui::row("registry", "HdRegistry", &format!("{} is recorded but not on the network: deploying a new one", hexf(r))),
        }
    }
    let reg = match reg {
        Some(r) => r,
        None => {
            if ledger.dry {
                ui::row("deploy", "HdRegistry", "once for this network (estimated after its class is declared)");
                ledger.item("deploy", "HdRegistry", Some(class), "not estimated: the registry is deployed first", None);
                return Ok(None);
            }
            let factory = ContractFactory::new_with_udc(class, acct, UdcSelector::New);
            let d = factory.deploy_v3(vec![], random_salt(), false);
            let addr = d.deployed_address();
            let sent = net::retry_stale(|| d.send()).await.map_err(|e| tx_error("deploying HdRegistry", e))?;
            let r = net::wait(client, sent.transaction_hash).await?;
            let fee = ledger.paid(&r.receipt);
            ledger.item("deploy", "HdRegistry", Some(class), "sent", u128::try_from(fee_amount(&r.receipt).to_biguint()).ok());
            ui::row("deploy", "HdRegistry", &format!("{} (fee {fee})", hexf(addr)));
            state.networks.entry(net.key.clone()).or_default().registry = Some(hexf(addr));
            state.save()?;
            addr
        }
    };
    if let Some(t) = token {
        let cur = net::call(client, reg, "value_token", vec![]).await.map_err(|e| anyhow!("registry value_token: {e}"))?;
        if cur.first().copied().unwrap_or_default() == Felt::ZERO {
            let call = Call { to: reg, selector: get_selector_from_name("set_value_token")?, calldata: vec![t] };
            execute(acct, client, vec![call], &format!("set_value_token({})", hexf(t)), ledger).await?;
        } else if cur[0] != t {
            ui::hint(&format!("the registry's value token stays {} (set once per registry)", hexf(cur[0])));
        }
    }
    Ok(Some(reg))
}

/// Declare and register the precompile classes the registry lacks.
async fn precompiles(acct: &Acct, client: &Client, reg: Option<Felt>, out: &Path, ledger: &mut Ledger) -> Result<()> {
    let mut calls = Vec::new();
    for (ident, name, addrs) in hd_lower::runtime::PRECOMPILE_CLASSES {
        let hash = declare(
            acct,
            client,
            &out.join(format!("{ident}.contract_class.json")),
            &out.join(format!("{ident}.compiled_contract_class.json")),
            ident,
            ledger,
        )
        .await?;
        let key = cairo_short_string_to_felt(name)?;
        let have = match reg {
            Some(r) => net::call(client, r, "class_of", vec![key]).await.map_err(|e| anyhow!("registry class_of: {e}"))?.first().copied(),
            None => None,
        };
        if have == Some(hash) {
            ui::row("", "", &format!("'{name}' ({addrs}) registered"));
        } else {
            calls.push(Call { to: reg.unwrap_or_default(), selector: get_selector_from_name("declare")?, calldata: vec![key, hash] });
        }
    }
    if !calls.is_empty() {
        if reg.is_none() {
            ui::row("invoke", "registry", "declare(name, class_hash) for each precompile class");
            return Ok(());
        }
        let n = calls.len();
        execute(acct, client, calls, &format!("registry.declare x{n} (precompile classes)"), ledger).await?;
    }
    Ok(())
}

pub(crate) fn random_salt() -> Felt {
    starknet_rust::signers::SigningKey::from_random().secret_scalar()
}

/// `out/<Name>/deployments.json`: where the contract is deployed, per network.
fn deployments_path(out: &Path) -> PathBuf {
    out.join("deployments.json")
}

fn record(out: &Path, net: &Net, entry: serde_json::Value) -> Result<()> {
    let p = deployments_path(out);
    let mut all: serde_json::Map<String, serde_json::Value> =
        std::fs::read_to_string(&p).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default();
    all.insert(net.key.clone(), entry);
    std::fs::write(&p, serde_json::to_string_pretty(&all)?)?;
    Ok(())
}

/// Address of the contract's last deployment on `net`.
fn deployed(out: &Path, net: &Net) -> Result<Felt> {
    let p = deployments_path(out);
    let all: serde_json::Value = serde_json::from_str(&read(&p).map_err(|_| anyhow!("no deployment recorded in {}; deploy first or pass --at <address>", ui::tilde(&p)))?)?;
    let a = all[&net.key]["address"].as_str().with_context(|| format!("no deployment on `{}` recorded in {}; pass --at <address>", net.key, ui::tilde(&p)))?;
    Ok(Felt::from_hex(a)?)
}

/// Starknet addresses (over 160 bits) among `args`: named by their literal,
/// mapped to the 160-bit alias the contract sees, through the registry (as
/// rt::alias::alias_of_at: claimed Ethereum addresses only with
/// `ethereum_accounts`; with `contract_aliases = "starknet"` and claims
/// off, the low 160 bits with no registry call).
async fn starknet_names(client: &Client, reg: Option<Felt>, args: &str, addr: hd_check::config::Addresses) -> Result<Names> {
    let mut names = Names::empty();
    for tok in args.split(|c: char| !c.is_ascii_alphanumeric()) {
        let Some(hex) = tok.strip_prefix("0x") else { continue };
        let Ok(v) = U256::from_str_radix(hex, 16) else { continue };
        // Starknet addresses are below 2^251; a longer literal is some
        // other word (a bytes32 argument, say), left to the ABI encoder.
        if v.bit_len() <= 160 || v.bit_len() > 251 {
            continue;
        }
        let felt = Felt::from_hex(tok).map_err(|_| anyhow!("`{tok}` is not a Starknet address"))?;
        if addr.starknet_aliases() && !addr.ethereum_accounts {
            names.add(tok, Address::from_slice(&felt.to_bytes_be()[12..]));
            continue;
        }
        let Some(r) = reg else { bail!("`{tok}` is a Starknet address; mapping it to an EVM address needs the network's registry") };
        let entry = if addr.ethereum_accounts { "alias_of" } else { "contract_alias_of" };
        let ret = net::call(client, r, entry, vec![felt]).await.map_err(|e| anyhow!("registry {entry}: {e}"))?;
        let mut alias = u256_of(&ret)?;
        if alias.is_zero() {
            alias = U256::from_be_slice(&felt.to_bytes_be()[12..]);
        }
        names.add(tok, Address::from_word(alias.into()));
    }
    Ok(names)
}

pub fn deploy(file: &Path, opts: &Options, a: DeployArgs) -> Result<()> {
    // Check the arguments before compiling or spending anything.
    let unit = crate::project::load(file, opts)?;
    let abi: JsonAbi = serde_json::from_value(unit.contract.abi.clone())?;
    // Starknet addresses are mapped later, through the registry.
    let later = |e: anyhow::Error| if e.to_string().contains("longer than 160 bits") { Ok(()) } else { Err(e) };
    crate::abi::constructor_args(&abi, &with_placeholder(a.args), &Names::empty()).map(|_| ()).or_else(later)?;
    if let Some(init) = a.init {
        let (text, value) = abi::split_value(&with_placeholder(init))?;
        if !value.is_zero() {
            bail!("--init cannot carry value");
        }
        abi::encode_call(&abi, &text, &Names::empty()).map(|_| ()).or_else(later).with_context(|| format!("--init `{init}`"))?;
    }
    // Contracts it creates (`new Child(...)`), transitively: each is built,
    // declared and registered under selector(name), where the lowered
    // `create` finds its class.
    // A child defined in another file is built from that file.
    let kids: Vec<(PathBuf, String)> = crate::cmd::forge::closure(&unit, std::slice::from_ref(&unit.contract))?
        .into_iter()
        .skip(1)
        .map(|u| {
            // A stored contract is always built from this file: from its own
            // file it sees fewer `[create] stored` codes and would be a
            // second class of the same contract to declare.
            let stored = unit.config.create.stored.contains(&u.contract.name);
            (if stored { file.to_path_buf() } else { unit.root.join(&u.contract.file) }, u.contract.name)
        })
        .collect();
    // Contracts it creates from stored creation code (`[create] stored`,
    // rt::create::stored_of): declared the same way.
    let mut kids = kids;
    for name in &unit.config.create.stored {
        if kids.iter().any(|(_, k)| k == name) {
            continue;
        }
        // Built from the same file, so its creation code is the one the
        // factory's build stores; names the sources lack are skipped (as
        // pipeline::stored_codes does).
        if unit.deployable.iter().any(|c| &c.name == name) {
            kids.push((file.to_path_buf(), name.clone()));
        }
    }
    let mut children = Vec::new();
    for (f, k) in &kids {
        children.push(crate::cmd::build::build(f, &Options { contract: Some(k), ..*opts })?);
    }
    let b = crate::cmd::build::build(file, opts)?;
    runtime()?.block_on(deploy_async(&b, &children, &abi, a))
}

/// The classes of a build, to declare in order: the parts of a split
/// contract first (their hashes are embedded in the main class), then the
/// main class. Each is (out directory, label).
fn class_labels(b: &crate::pipeline::Built) -> Result<Vec<(PathBuf, String)>> {
    let name = &b.unit.contract.name;
    let out = &b.out_dir;
    let mut labels = Vec::new();
    // Linked library classes (dependencies first): never deployed, run by
    // library call at the class hashes embedded in their callers.
    for c in b.libraries.iter().flat_map(|l| l.classes.iter().skip(1).chain(l.classes.first())) {
        let h = class_hash_of(&out.join(format!("{}.contract_class.json", c.name)))?;
        if h != c.class_hash {
            bail!("library class {} hashes to {} but the build embeds {:#x}; rebuild", c.name, hexf(h), c.class_hash);
        }
        labels.push((out.clone(), c.name.clone()));
    }
    if let Some(plan) = std::fs::read_to_string(crate::pipeline::split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t))
        && plan.is_split()
    {
        let ident = name.replace('$', "_S");
        let parts = plan.class_names(&ident);
        for (p, want) in parts.iter().zip(&plan.hashes) {
            let h = class_hash_of(&out.join(format!("{p}.contract_class.json")))?;
            if hexf(h) != format!("{:#066x}", Felt::from_hex(want)?) {
                bail!("part class {p} hashes to {} but {name} embeds {want}; rebuild", hexf(h));
            }
            labels.push((out.clone(), p.clone()));
        }
    }
    labels.push((out.clone(), name.clone()));
    Ok(labels)
}

/// A `[links]` entry with `native = "0x..."` that this build needs on the
/// network: the registry must resolve `evm` to `native`, through the
/// adapter class when there is one.
struct NativeLink {
    name: String,
    evm: String,
    alias_low: Felt,
    alias_high: Felt,
    native: Felt,
    /// The adapter class (its label in out/, its hash).
    adapter: Option<(String, Felt)>,
}

/// The native links `deploy` sets up: those with an adapter class in this
/// build, and those the contract calls by address literal. `$value_token`
/// links are for the local runner only.
fn native_links(b: &crate::pipeline::Built) -> Result<Vec<NativeLink>> {
    let mut out = Vec::new();
    for (name, l) in &b.unit.config.links {
        let Some(native) = l.native.as_deref() else { continue };
        let built = b.adapters.iter().any(|(n, _)| n == name);
        let used = b.report.findings.iter().any(|f| f.link.as_deref() == Some(name.as_str()));
        if (!built && !used) || native.starts_with('$') {
            continue;
        }
        let alias: U256 = l.evm.parse::<Address>().map_err(|e| anyhow!("link {name}: evm `{}`: {e}", l.evm))?.into_word().into();
        let adapter = if built {
            let ident = hd_lower::adapter::ident(name);
            Some((ident.clone(), class_hash_of(&b.out_dir.join(format!("{ident}.contract_class.json")))?))
        } else {
            None
        };
        out.push(NativeLink {
            name: name.clone(),
            evm: l.evm.clone(),
            alias_low: Felt::from((alias & U256::from(u128::MAX)).to::<u128>()),
            alias_high: Felt::from((alias >> 128usize).to::<u128>()),
            native: Felt::from_hex(native).map_err(|_| anyhow!("link {name}: native `{native}` is not a Starknet address"))?,
            adapter,
        });
    }
    Ok(out)
}

/// The registry calls that make `resolve(alias)` give the link's native
/// contract and adapter, given what it gives now (`to`, `adapter`):
/// `link` when the alias is free, `set_adapter` when the adapter differs.
/// An alias already resolving elsewhere is an error (the registry never
/// relinks).
fn native_link_calls(n: &NativeLink, to: Felt, adapter: Felt) -> Result<Vec<(&'static str, Vec<Felt>)>> {
    let mut calls = Vec::new();
    if to == Felt::ZERO {
        calls.push(("link", vec![n.alias_low, n.alias_high, n.native]));
    } else if to != n.native {
        bail!("link {}: the registry already resolves {} to {}, not {}", n.name, n.evm, hexf(to), hexf(n.native));
    }
    if let Some((_, h)) = &n.adapter
        && *h != adapter
    {
        calls.push(("set_adapter", vec![n.alias_low, n.alias_high, *h]));
    }
    Ok(calls)
}

/// A contract class read from `out/`, ready to declare.
struct ClassFile {
    label: String,
    dir: PathBuf,
    hash: Felt,
    flat: Arc<starknet_rust::core::types::FlattenedSierraClass>,
    blake: Felt,
}

fn class_file(out: &Path, label: &str) -> Result<ClassFile> {
    let sierra = out.join(format!("{label}.contract_class.json"));
    let class: SierraClass = serde_json::from_str(&read(&sierra)?).with_context(|| format!("parsing {}", sierra.display()))?;
    let flat = class.flatten().map_err(|e| anyhow!("{e}"))?;
    let (blake, _) = hd_cairo::class_hash::compiled_class_hashes(&read(&out.join(format!("{label}.compiled_contract_class.json")))?)?;
    Ok(ClassFile { label: label.to_string(), dir: out.to_path_buf(), hash: flat.class_hash(), flat: Arc::new(flat), blake })
}

/// Fee estimates of declaring `decls` and then sending `calls`, as one
/// sequence (each sees the state the previous leaves, as when sent in
/// order): the deployment of a class not declared yet can be estimated.
/// Nothing is sent. One estimate per transaction, the invoke last.
async fn estimate_sequence(acct: &Acct, client: &Client, decls: &[ClassFile], calls: Vec<Call>) -> Result<Vec<starknet_rust::core::types::FeeEstimate>> {
    use starknet_rust::accounts::ConnectedAccount;
    use starknet_rust::core::types::{BroadcastedTransaction, SimulationFlagForEstimateFee};
    use starknet_rust::providers::Provider;
    let nonce = acct.get_nonce().await.map_err(|e| anyhow!("account nonce: {e}"))?;
    let mut txs = Vec::new();
    for (i, c) in decls.iter().enumerate() {
        let d = acct
            .declare_v3(c.flat.clone(), c.blake)
            .nonce(nonce + Felt::from(i as u64))
            .l1_gas(0)
            .l1_gas_price(0)
            .l2_gas(0)
            .l2_gas_price(0)
            .l1_data_gas(0)
            .l1_data_gas_price(0)
            .tip(0)
            .prepared()
            .map_err(|e| anyhow!("{e}"))?;
        txs.push(BroadcastedTransaction::Declare(d.get_declare_request(true, false).await.map_err(|e| anyhow!("signing {}: {e:?}", c.label))?));
    }
    let x = acct
        .execute_v3(calls)
        .nonce(nonce + Felt::from(decls.len() as u64))
        .l1_gas(0)
        .l1_gas_price(0)
        .l2_gas(0)
        .l2_gas_price(0)
        .l1_data_gas(0)
        .l1_data_gas_price(0)
        .tip(0)
        .prepared()
        .map_err(|e| anyhow!("{e}"))?;
    txs.push(BroadcastedTransaction::Invoke(x.get_invoke_request(true, false).await.map_err(|e| anyhow!("signing: {e:?}"))?));
    let est = client.estimate_fee(txs, [SimulationFlagForEstimateFee::SkipValidate], acct.block_id()).await.map_err(|e| anyhow!("{e:?}"))?;
    Ok(est)
}

async fn deploy_async(b: &crate::pipeline::Built, children: &[crate::pipeline::Built], abi: &JsonAbi, a: DeployArgs<'_>) -> Result<()> {
    let name = &b.unit.contract.name;
    let mut state = State::load()?;
    let net = Net::resolve(a.network, &state)?;
    let client = net.client()?;
    let chain_id = net::call_chain_id(&client, &net).await?;
    let (acct, who) = net::account(&a.account, &net, &client, chain_id).await?;
    let token = match a.value_token {
        "eth" | "ETH" => Some(Felt::from_hex(net::ETH)?),
        "strk" | "STRK" => Some(Felt::from_hex(net::STRK)?),
        "none" => None,
        t => Some(Felt::from_hex(t).map_err(|_| anyhow!("--value-token takes eth, strk, none or an ERC20 address"))?),
    };
    ui::blank();
    ui::step(if a.dry_run { "Planning" } else { "Deploying" }, &format!("{name} to {} ({})", net.key, starknet_rust::core::utils::parse_cairo_short_string(&chain_id).unwrap_or_default()));
    ui::row("account", "", &who);
    let mut ledger = Ledger { dry: a.dry_run, scope: "network", ..Default::default() };
    let out = &b.out_dir;
    let ctor_text = with_deployer(a.args, acct.address());
    let init_text = a.init.map(|i| with_deployer(i, acct.address()));
    let mut summary = serde_json::json!({
        "contract": name, "network": net.key, "dry_run": a.dry_run, "account": hexf(acct.address()),
        "args": ctor_text, "init": init_text,
    });

    // Once per network: registry, value token, precompile classes.
    let reg = registry(&acct, &client, &net, &mut state, out, token, &mut ledger).await?;
    precompiles(&acct, &client, reg, out, &mut ledger).await?;
    ledger.scope = "contract";

    // The classes: those of the contracts it creates, then its own.
    let mut labels = Vec::new();
    for c in children {
        labels.extend(class_labels(c)?);
    }
    labels.extend(class_labels(b)?);

    // A dry run on a network with a registry estimates the declarations and
    // the deployment as one sequence; otherwise each class on its own.
    let Some(reg) = reg else {
        for (dir, l) in &labels {
            declare(&acct, &client, &dir.join(format!("{l}.contract_class.json")), &dir.join(format!("{l}.compiled_contract_class.json")), l, &mut ledger).await?;
        }
        ui::row("deploy", name, "after the registry exists (no estimate yet)");
        ledger.item("deploy", name, None, "not estimated: the network has no registry yet", None);
        summary["class_hash"] = serde_json::json!(class_hash_of(&out.join(format!("{name}.contract_class.json"))).ok().map(hexf));
        finish(&ledger, summary, a.json);
        return Ok(());
    };
    let names = starknet_names(&client, Some(reg), &ctor_text, b.unit.config.addresses).await?;
    let args = crate::abi::constructor_args(abi, &ctor_text, &names)?;
    let mut calldata = vec![-Felt::ONE, reg];
    calldata.extend(hd_cairo::run::encode_bytes(&args));
    let salt = match a.salt {
        Some(s) => Felt::from_hex(s).or_else(|_| Felt::from_dec_str(s)).map_err(|_| anyhow!("--salt takes a felt"))?,
        None => random_salt(),
    };
    let class = class_hash_of(&out.join(format!("{name}.contract_class.json")))?;
    let addr = starknet_rust::core::utils::get_udc_deployed_address(salt, class, &starknet_rust::core::utils::UdcUniqueness::NotUnique, &calldata);
    // The deployment through the UDC, then the init call in the same transaction.
    let mut udc = vec![class, salt, Felt::ZERO, Felt::from(calldata.len() as u64)];
    udc.extend(&calldata);
    // Created contracts' classes, registered under selector(name) in the
    // same transaction, before the constructor that creates them runs
    // (as the registry admin; already registered ones are skipped).
    let mut calls = Vec::new();
    for c in children {
        let cname = &c.unit.contract.name;
        let key = get_selector_from_name(cname)?;
        let hash = class_hash_of(&c.out_dir.join(format!("{cname}.contract_class.json")))?;
        let have = net::call(&client, reg, "class_of", vec![key]).await.map_err(|e| anyhow!("registry class_of: {e}"))?.first().copied();
        if have == Some(hash) {
            ui::row("", "", &format!("{cname} (created by {name}) registered"));
        } else {
            ui::row("register", cname, &format!("declare(selector(\"{cname}\"), {}) in the deployment's transaction", hexf(hash)));
            calls.push(Call { to: reg, selector: get_selector_from_name("declare")?, calldata: vec![key, hash] });
        }
    }
    // Native links: declare each adapter class and, as the registry admin,
    // link the alias and set its adapter before the constructor runs.
    let natives = native_links(b)?;
    for n in &natives {
        let have = net::call(&client, reg, "resolve", vec![n.alias_low, n.alias_high]).await.map_err(|e| anyhow!("registry resolve: {e}"))?;
        let (to, adapter) = (have.first().copied().unwrap_or_default(), have.get(2).copied().unwrap_or_default());
        let mut sent = Vec::new();
        for (entry, cd) in native_link_calls(n, to, adapter)? {
            sent.push(entry);
            calls.push(Call { to: reg, selector: get_selector_from_name(entry)?, calldata: cd });
        }
        if let Some((ident, _)) = &n.adapter {
            labels.insert(labels.len() - 1, (out.clone(), ident.clone()));
        }
        let status = if sent.is_empty() { "linked".to_string() } else { format!("{} in the deployment's transaction", sent.join(" + ")) };
        ui::row("link", &n.name, &format!("{} -> {} ({status})", n.evm, hexf(n.native)));
    }
    calls.push(Call { to: UdcSelector::New.address(), selector: get_selector_from_name("deployContract")?, calldata: udc });
    let mut init_sig = None;
    if let Some(init) = &init_text {
        let inames = starknet_names(&client, Some(reg), init, b.unit.config.addresses).await?;
        let c = abi::encode_call(abi, init, &inames)?;
        let enc = hd_cairo::run::encode_bytes(&c.calldata);
        let mut cd = vec![Felt::from(enc.len() as u64)];
        cd.extend(enc);
        init_sig = Some(c.func.signature());
        calls.push(Call { to: addr, selector: get_selector_from_name("__evm_call")?, calldata: cd });
    }
    let what = match &init_sig {
        Some(s) => format!("{name} + {s}"),
        None => name.clone(),
    };
    summary["address"] = serde_json::json!(hexf(addr));
    summary["class_hash"] = serde_json::json!(hexf(class));

    if ledger.dry {
        let mut todo = Vec::new();
        for (dir, l) in &labels {
            let c = class_file(dir, l)?;
            if net::declared(&client, c.hash).await? {
                ui::row("class", l, &format!("{} (already declared)", hexf(c.hash)));
                ledger.item("declare", l, Some(c.hash), "already declared", Some(0));
            } else {
                todo.push(c);
            }
        }
        match estimate_sequence(&acct, &client, &todo, calls).await {
            Ok(est) => {
                for (c, e) in todo.iter().zip(&est) {
                    ledger.total += e.overall_fee;
                    ledger.item("declare", &c.label, Some(c.hash), "estimated", Some(e.overall_fee));
                    ui::row("declare", &c.label, &format!("{} (estimated fee {})", hexf(c.hash), strk(e.overall_fee)));
                }
                let e = est.last().context("no estimate for the deployment")?;
                ledger.total += e.overall_fee;
                ledger.item("deploy", &what, Some(class), "estimated", Some(e.overall_fee));
                ui::row("deploy", &what, &format!("at {} (estimated fee {})", hexf(addr), strk(e.overall_fee)));
            }
            Err(e) => {
                // The whole sequence failed (a revert, or an RPC that limits
                // request size): estimate the declarations one by one.
                let why = net::explain_revert(&format!("{e:?}"), &[abi]);
                for c in &todo {
                    declare(&acct, &client, &c.dir.join(format!("{}.contract_class.json", c.label)), &c.dir.join(format!("{}.compiled_contract_class.json", c.label)), &c.label, &mut ledger).await?;
                }
                ledger.item("deploy", &what, Some(class), &format!("estimate failed: {why}"), None);
                ui::row("deploy", &what, &format!("fee estimate failed: {why}"));
            }
        }
        finish(&ledger, summary, a.json);
        return Ok(());
    }

    for (dir, l) in &labels {
        declare(&acct, &client, &dir.join(format!("{l}.contract_class.json")), &dir.join(format!("{l}.compiled_contract_class.json")), l, &mut ledger).await?;
    }
    let sent = net::retry_stale(|| async { acct.execute_v3(calls.clone()).send().await }).await.map_err(|e| {
        let msg = format!("{e:?}");
        anyhow!("deploying {what} failed: {}", net::explain_revert(&msg, &[abi]))
    })?;
    let r = net::wait(&client, sent.transaction_hash).await.map_err(|e| anyhow!("{}", net::explain_revert(&e.to_string(), &[abi])))?;
    let fee = ledger.paid(&r.receipt);
    ledger.item("deploy", &what, Some(class), "sent", u128::try_from(fee_amount(&r.receipt).to_biguint()).ok());
    // The receipt says the contract exists; a load-balanced node that has
    // not caught up yet answers "Contract not found" for a few seconds.
    let mut alias_res = net::call(&client, addr, "__hd_alias", vec![]).await;
    for _ in 0..20 {
        match &alias_res {
            Err(e) if e.to_string().contains("Contract not found") => {
                tokio::time::sleep(std::time::Duration::from_secs(3)).await;
                alias_res = net::call(&client, addr, "__hd_alias", vec![]).await;
            }
            _ => break,
        }
    }
    let alias = alias_res.map_err(|e| anyhow!("__hd_alias: {e}")).and_then(|r| u256_of(&r))?;
    let alias = Address::from_word(alias.into());

    // Constructor (and init) events.
    let names_out = Names::empty();
    let evs: Vec<String> = r.receipt.events().iter().filter(|e| e.from_address == addr).map(|e| fmt_event(abi, &e.keys, &e.data, &names_out)).collect();

    ui::step("Deployed", &format!("{name} in {} transactions, fees {}", ledger.sent, strk(ledger.total)));
    ui::blank();
    ui::row("contract", name, &hexf(addr));
    ui::row("", "evm address", &format!("{} (address(this) inside the contract)", alias.to_checksum(None)));
    ui::row("", "class", &hexf(class));
    ui::row("", "registry", &hexf(reg));
    if let Some(s) = &init_sig {
        ui::row("", "init", &format!("{s} (in the deployment's transaction)"));
    }
    ui::row("", "tx", &format!("{} (fee {fee})", hexf(sent.transaction_hash)));
    for e in &evs {
        ui::row("", "event", e);
    }
    if let Some(l) = net.link("contract", addr) {
        ui::row("explorer", "", &l);
    }
    let rec = serde_json::json!({"address": hexf(addr), "evm_address": alias.to_checksum(None), "class_hash": hexf(class), "registry": hexf(reg), "tx": hexf(sent.transaction_hash), "block": r.block.block_number(), "init": init_sig});
    record(out, &net, rec.clone())?;
    ui::blank();
    if let Some((n, sig)) = b.lowered.entries.first() {
        ui::hint(&format!("typed entry points, e.g. `{n}` for {sig}: callable from starknet.js, sncast and explorers with the class ABI"));
    }
    ui::hint(&format!("call it: hyperdrive call <file.sol> \"<function>(<args>)\" --network {}", net.key));
    summary["evm_address"] = rec["evm_address"].clone();
    summary["tx"] = rec["tx"].clone();
    summary["block"] = rec["block"].clone();
    if a.json {
        summary["steps"] = serde_json::json!(ledger.items);
        summary["fees"] = fees_json(&ledger);
        println!("{}", serde_json::to_string_pretty(&summary)?);
    }
    Ok(())
}

fn fees_json(ledger: &Ledger) -> serde_json::Value {
    let unknown = ledger.items.iter().any(|i| i["fee"].is_null());
    serde_json::json!({
        "unit": "FRI",
        "network": ledger.scope_total("network").to_string(),
        "contract": ledger.scope_total("contract").to_string(),
        "total": ledger.total.to_string(),
        "complete": !unknown,
    })
}

/// End of a dry run: the total, and the JSON summary when asked.
fn finish(ledger: &Ledger, mut summary: serde_json::Value, json: bool) {
    ui::blank();
    ui::step("Dry run", &format!("nothing sent; estimated fees so far {}", strk(ledger.total)));
    if json {
        summary["steps"] = serde_json::json!(ledger.items);
        summary["fees"] = fees_json(ledger);
        println!("{}", serde_json::to_string_pretty(&summary).unwrap_or_default());
    }
}

/// A contract event as `Name(arg: value, ...)`: keys are the EVM topics (two felts each), data `[len, chunks...]`.
fn fmt_event(abi: &JsonAbi, keys: &[Felt], data: &[Felt], names: &Names) -> String {
    let mut topics = Vec::new();
    for pair in keys.chunks(2) {
        let mut t = [0u8; 32];
        if let [h, l] = pair {
            t[..16].copy_from_slice(&h.to_bytes_be()[16..]);
            t[16..].copy_from_slice(&l.to_bytes_be()[16..]);
        }
        topics.push(t);
    }
    let bytes = hd_cairo::run::decode_bytes(data).unwrap_or_default();
    abi::fmt_event(&[abi], &topics, &bytes, names)
}

pub struct CallArgs<'a> {
    pub network: &'a str,
    pub call: &'a str,
    pub at: Option<&'a str>,
    /// For `invoke`.
    pub account: Option<AccountSpec<'a>>,
    /// `invoke --dry-run`: simulate and estimate the fee, send nothing.
    pub dry_run: bool,
}

/// `hyperdrive call` (read-only) and `hyperdrive invoke` (a transaction).
pub fn call(file: &Path, opts: &Options, a: CallArgs) -> Result<bool> {
    let was = ui::is_quiet();
    ui::set_quiet(true);
    let unit = crate::project::load(file, opts);
    ui::set_quiet(was);
    let unit = unit?;
    let abi: JsonAbi = serde_json::from_value(unit.contract.abi.clone())?;
    let out = unit.root.join("out").join(&unit.contract.name);
    runtime()?.block_on(call_async(&abi, &out, unit.config.addresses, a))
}

async fn call_async(abi: &JsonAbi, out: &Path, addr: hd_check::config::Addresses, a: CallArgs<'_>) -> Result<bool> {
    let state = State::load()?;
    let net = Net::resolve(a.network, &state)?;
    let client = net.client()?;
    let at = match a.at {
        Some(s) => Felt::from_hex(s).map_err(|_| anyhow!("--at takes a Starknet address"))?,
        None => deployed(out, &net)?,
    };
    let reg = state.networks.get(&net.key).and_then(|n| n.registry.clone()).and_then(|r| Felt::from_hex(&r).ok());
    // `$deployer`: the signing account (invoke only).
    let acct_pair = match &a.account {
        Some(spec) => {
            let chain_id = net::call_chain_id(&client, &net).await?;
            Some(net::account(spec, &net, &client, chain_id).await?)
        }
        None if a.call.contains(DEPLOYER) => bail!("`{DEPLOYER}` names the signing account: use `hyperdrive invoke` with an account"),
        None => None,
    };
    let call_text = match &acct_pair {
        Some((acct, _)) => with_deployer(a.call, acct.address()),
        None => a.call.to_string(),
    };
    let (text, value) = abi::split_value(&call_text)?;
    let names = starknet_names(&client, reg, &text, addr).await?;
    let c = abi::encode_call(abi, &text, &names)?;
    // `__evm_call(calldata: Span<felt252>)`: the Span is length-prefixed.
    let enc = hd_cairo::run::encode_bytes(&c.calldata);
    let mut calldata = vec![Felt::from(enc.len() as u64)];
    calldata.extend(enc);
    let sig = c.func.signature();

    let Some((acct, who)) = acct_pair else {
        if !value.is_zero() {
            bail!("a call cannot carry value; use `hyperdrive invoke`");
        }
        return match net::call(&client, at, "__evm_call", calldata).await {
            Ok(ret) => {
                let data = hd_cairo::run::decode_bytes(ret.get(1..).unwrap_or_default())?;
                ui::row(&sig, "->", &abi::fmt_return(&c.func, &data, &names));
                Ok(true)
            }
            Err(e) => {
                ui::row(&sig, "reverted", &net::explain_revert(&format!("{e:?}"), &[abi]));
                Ok(false)
            }
        };
    };

    let mut calls = Vec::new();
    if value.is_zero() {
        calls.push(Call { to: at, selector: get_selector_from_name("__evm_call")?, calldata });
    } else {
        let reg = reg.context("sending value needs the network's registry (deploy with hyperdrive first)")?;
        let token = net::call(&client, reg, "value_token", vec![]).await.map_err(|e| anyhow!("registry value_token: {e}"))?;
        let token = token.first().copied().filter(|t| *t != Felt::ZERO).context("the registry has no value token")?;
        let v: [u8; 32] = value.to_be_bytes();
        let (hi, lo) = (Felt::from_bytes_be_slice(&v[..16]), Felt::from_bytes_be_slice(&v[16..]));
        calls.push(Call { to: token, selector: get_selector_from_name("approve")?, calldata: vec![at, lo, hi] });
        let mut cd = calldata;
        cd.push(lo);
        cd.push(hi);
        calls.push(Call { to: at, selector: get_selector_from_name("__evm_call_value")?, calldata: cd });
    }
    ui::row("account", "", &who);
    // Simulate first: a revert is reported without paying for it.
    // Some public RPCs do not serve starknet_simulateTransactions; a fee
    // estimate still catches a revert, without the return values.
    let ret = match acct.execute_v3(calls.clone()).simulate(false, true).await {
        Ok(sim) => {
            let TransactionTrace::Invoke(trace) = sim.transaction_trace else { bail!("unexpected simulation trace") };
            match trace.execute_invocation {
                ExecuteInvocation::Reverted(r) => {
                    ui::row(&sig, "reverted", &format!("{} (simulated; nothing sent)", net::explain_revert(&r.revert_reason, &[abi])));
                    return Ok(false);
                }
                ExecuteInvocation::Success(inv) => find_result(&inv, at).unwrap_or_default(),
            }
        }
        Err(e) if net::method_unavailable(&format!("{e:?}")) => {
            if let Err(e) = acct.execute_v3(calls.clone()).estimate_fee().await {
                ui::row(&sig, "reverted", &format!("{} (estimated; nothing sent)", net::explain_revert(&format!("{e:?}"), &[abi])));
                return Ok(false);
            }
            Vec::new()
        }
        Err(e) => return Err(tx_error(&sig, e)),
    };
    if a.dry_run {
        let e = acct.execute_v3(calls.clone()).estimate_fee().await.map_err(|e| anyhow!("{}", net::explain_revert(&format!("{e:?}"), &[abi])))?;
        let data = hd_cairo::run::decode_bytes(ret.get(1..).unwrap_or_default()).unwrap_or_default();
        ui::row(&sig, "->", &abi::fmt_return(&c.func, &data, &names));
        ui::row("", "fee", &format!("estimated {} (dry run; nothing sent)", strk(e.overall_fee)));
        return Ok(true);
    }
    let sent = net::retry_stale(|| async { acct.execute_v3(calls.clone()).send().await }).await.map_err(|e| tx_error(&sig, e))?;
    let r = net::wait(&client, sent.transaction_hash).await.map_err(|e| anyhow!("{}", net::explain_revert(&e.to_string(), &[abi])))?;
    let data = hd_cairo::run::decode_bytes(ret.get(1..).unwrap_or_default()).unwrap_or_default();
    ui::row(&sig, "->", &abi::fmt_return(&c.func, &data, &names));
    for e in r.receipt.events().iter().filter(|e| e.from_address == at) {
        ui::row("", "event", &fmt_event(abi, &e.keys, &e.data, &names));
    }
    ui::row("", "tx", &format!("{} (fee {})", hexf(sent.transaction_hash), net::fee(&r.receipt)));
    if let Some(l) = net.link("tx", sent.transaction_hash) {
        ui::row("explorer", "", &l);
    }
    Ok(true)
}

/// Parses one raw felt argument: decimal, or `0x` hex.
fn parse_felt(s: &str) -> Result<Felt> {
    let s = s.trim();
    if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        return Felt::from_hex(&format!("0x{h}")).map_err(|_| anyhow!("not a felt: {s}"));
    }
    Felt::from_dec_str(s).map_err(|_| anyhow!("not a felt: {s} (decimal or 0x hex)"))
}

/// `hyperdrive starknet-invoke`: a transaction to a native Cairo entry point
/// with raw felt arguments. Simulates first, like `invoke`.
pub fn starknet_invoke(network: &str, address: &str, entry: &str, args: &[String], spec: AccountSpec, dry_run: bool) -> Result<bool> {
    let to = parse_felt(address).context("the address")?;
    let calldata = args.iter().map(|s| parse_felt(s)).collect::<Result<Vec<_>>>()?;
    let call = Call { to, selector: get_selector_from_name(entry)?, calldata };
    runtime()?.block_on(async move {
        let state = State::load()?;
        let net = Net::resolve(network, &state)?;
        let client = net.client()?;
        let chain_id = net::call_chain_id(&client, &net).await?;
        let (acct, who) = net::account(&spec, &net, &client, chain_id).await?;
        let calls = vec![call];
        ui::row("account", "", &who);
        if let Err(e) = acct.execute_v3(calls.clone()).estimate_fee().await {
            ui::row(entry, "reverted", &format!("{} (estimated; nothing sent)", net::explain_revert(&format!("{e:?}"), &[])));
            return Ok(false);
        }
        if dry_run {
            let e = acct.execute_v3(calls.clone()).estimate_fee().await.map_err(|e| anyhow!("{e:?}"))?;
            ui::row(entry, "fee", &format!("estimated {} (dry run; nothing sent)", strk(e.overall_fee)));
            return Ok(true);
        }
        let sent = net::retry_stale(|| async { acct.execute_v3(calls.clone()).send().await }).await.map_err(|e| tx_error(entry, e))?;
        let r = net::wait(&client, sent.transaction_hash).await.map_err(|e| anyhow!("{e}"))?;
        ui::row(entry, "tx", &format!("{} (fee {})", hexf(sent.transaction_hash), net::fee(&r.receipt)));
        if let Some(l) = net.link("tx", sent.transaction_hash) {
            ui::row("explorer", "", &l);
        }
        Ok(true)
    })
}

/// The result of the call into `at` in an invocation tree.
fn find_result(inv: &FunctionInvocation, at: Felt) -> Option<Vec<Felt>> {
    if inv.contract_address == at {
        return Some(inv.result.clone());
    }
    inv.calls.iter().find_map(|c| find_result(c, at))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_felts_parse_decimal_and_hex() {
        assert_eq!(parse_felt("1000").unwrap(), Felt::from(1000u64));
        assert_eq!(parse_felt("0x3e8").unwrap(), Felt::from(1000u64));
        assert!(parse_felt("1e3").is_err());
        assert!(parse_felt("0xzz").is_err());
    }

    fn link(adapter: Option<u64>) -> NativeLink {
        NativeLink {
            name: "PRAGMA".into(),
            evm: "0xaf622c848b2499b66b41d611bac95e13cfca131a".into(),
            alias_low: Felt::from(1u64),
            alias_high: Felt::from(2u64),
            native: Felt::from(0x36u64),
            adapter: adapter.map(|h| ("Adapter_PRAGMA".to_string(), Felt::from(h))),
        }
    }

    #[test]
    fn native_link_calls_only_what_is_missing() {
        let names = |v: Vec<(&'static str, Vec<Felt>)>| v.into_iter().map(|(n, _)| n).collect::<Vec<&'static str>>();
        // A free alias: link, then the adapter.
        let c = native_link_calls(&link(Some(7)), Felt::ZERO, Felt::ZERO).unwrap();
        assert_eq!(c[0].1, vec![Felt::from(1u64), Felt::from(2u64), Felt::from(0x36u64)]);
        assert_eq!(c[1].1, vec![Felt::from(1u64), Felt::from(2u64), Felt::from(7u64)]);
        assert_eq!(names(c), vec!["link", "set_adapter"]);
        // Linked with this adapter: nothing to send.
        assert!(native_link_calls(&link(Some(7)), Felt::from(0x36u64), Felt::from(7u64)).unwrap().is_empty());
        // Linked with another adapter class (a rebuilt adapter): replace it.
        assert_eq!(names(native_link_calls(&link(Some(7)), Felt::from(0x36u64), Felt::from(6u64)).unwrap()), vec!["set_adapter"]);
        // A plain native link (speaks __evm_call): link only.
        assert_eq!(names(native_link_calls(&link(None), Felt::ZERO, Felt::ZERO).unwrap()), vec!["link"]);
        // The alias resolves to another contract: refuse.
        assert!(native_link_calls(&link(Some(7)), Felt::from(0x99u64), Felt::ZERO).is_err());
    }
}
