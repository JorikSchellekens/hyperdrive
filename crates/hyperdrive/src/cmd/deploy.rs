//! `hyperdrive deploy`, `call` and `invoke`: a compiled contract on a
//! Starknet network.
//!
//! `deploy` does what `build` prints as hints: once per network it deploys
//! the HdRegistry, sets its value token and declares and registers the
//! precompile classes (each step skipped when the chain already has it);
//! then it declares the contract's classes (part classes of a split
//! contract first) and deploys it with the Solidity constructor arguments.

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
        return Ok(hash);
    }
    let (blake, poseidon) = hd_cairo::class_hash::compiled_class_hashes(&read(casm)?)?;
    let flat = Arc::new(flat);
    if ledger.dry {
        match acct.declare_v3(flat.clone(), blake).estimate_fee().await {
            Ok(e) => {
                ledger.total += e.overall_fee;
                ui::row("declare", label, &format!("{} (estimated fee {})", hexf(hash), strk(e.overall_fee)));
            }
            Err(e) => ui::row("declare", label, &format!("{} (fee estimate failed: {})", hexf(hash), net::explain_revert(&format!("{e:?}"), &[]))),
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
            return Ok(hash);
        }
        Err(e) => return Err(tx_error(&format!("declaring {label}"), e)),
    };
    let r = net::wait(client, sent.transaction_hash).await?;
    let fee = ledger.paid(&r.receipt);
    ui::row("declare", label, &format!("{} (fee {fee})", hexf(hash)));
    Ok(hash)
}

/// Send `calls` from the account and wait. Returns the receipt.
pub(crate) async fn execute(acct: &Acct, client: &Client, calls: Vec<Call>, what: &str, ledger: &mut Ledger) -> Result<Option<starknet_rust::core::types::TransactionReceiptWithBlockInfo>> {
    if ledger.dry {
        match acct.execute_v3(calls).estimate_fee().await {
            Ok(e) => {
                ledger.total += e.overall_fee;
                ui::row("invoke", what, &format!("estimated fee {}", strk(e.overall_fee)));
            }
            Err(e) => ui::row("invoke", what, &format!("fee estimate failed: {}", net::explain_revert(&format!("{e:?}"), &[]))),
        }
        return Ok(None);
    }
    let sent = net::retry_stale(|| async { acct.execute_v3(calls.clone()).send().await }).await.map_err(|e| tx_error(what, e))?;
    let r = net::wait(client, sent.transaction_hash).await?;
    let fee = ledger.paid(&r.receipt);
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
                return Ok(None);
            }
            let factory = ContractFactory::new_with_udc(class, acct, UdcSelector::New);
            let d = factory.deploy_v3(vec![], random_salt(), false);
            let addr = d.deployed_address();
            let sent = net::retry_stale(|| d.send()).await.map_err(|e| tx_error("deploying HdRegistry", e))?;
            let r = net::wait(client, sent.transaction_hash).await?;
            let fee = ledger.paid(&r.receipt);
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
        if v.bit_len() <= 160 {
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
    crate::abi::constructor_args(&abi, a.args, &Names::empty()).or_else(|e| {
        // Starknet addresses are mapped later, through the registry.
        if e.to_string().contains("longer than 160 bits") { Ok(Vec::new()) } else { Err(e) }
    })?;
    let b = crate::cmd::build::build(file, opts)?;
    runtime()?.block_on(deploy_async(&b, &abi, a))
}

async fn deploy_async(b: &crate::pipeline::Built, abi: &JsonAbi, a: DeployArgs<'_>) -> Result<()> {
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
    let mut ledger = Ledger { dry: a.dry_run, ..Default::default() };
    let out = &b.out_dir;

    // Once per network: registry, value token, precompile classes.
    let reg = registry(&acct, &client, &net, &mut state, out, token, &mut ledger).await?;
    precompiles(&acct, &client, reg, out, &mut ledger).await?;

    // The contract's classes: parts of a split contract first (their hashes are embedded in the main class).
    if let Some(plan) = std::fs::read_to_string(crate::pipeline::split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t))
        && plan.is_split()
    {
        let ident = name.replace('$', "_S");
        let mut parts = Vec::new();
        if plan.ctor {
            parts.push(format!("{ident}_Ctor"));
        }
        parts.extend((1..=plan.parts.len()).map(|i| format!("{ident}_P{i}")));
        for (p, want) in parts.iter().zip(&plan.hashes) {
            let h = declare(&acct, &client, &out.join(format!("{p}.contract_class.json")), &out.join(format!("{p}.compiled_contract_class.json")), p, &mut ledger).await?;
            if hexf(h) != format!("{:#066x}", Felt::from_hex(want)?) {
                bail!("part class {p} hashes to {} but {name} embeds {want}; rebuild", hexf(h));
            }
        }
    }
    let class = declare(&acct, &client, &out.join(format!("{name}.contract_class.json")), &out.join(format!("{name}.compiled_contract_class.json")), name, &mut ledger).await?;

    let Some(reg) = reg else {
        ui::row("deploy", name, "after the registry exists (no estimate yet)");
        finish_plan(&ledger);
        return Ok(());
    };
    let names = starknet_names(&client, Some(reg), a.args, b.unit.config.addresses).await?;
    let args = crate::abi::constructor_args(abi, a.args, &names)?;
    let mut calldata = vec![-Felt::ONE, reg];
    calldata.extend(hd_cairo::run::encode_bytes(&args));
    let salt = match a.salt {
        Some(s) => Felt::from_hex(s).or_else(|_| Felt::from_dec_str(s)).map_err(|_| anyhow!("--salt takes a felt"))?,
        None => random_salt(),
    };
    let factory = ContractFactory::new_with_udc(class, &acct, UdcSelector::New);
    let d = factory.deploy_v3(calldata, salt, false);
    let addr = d.deployed_address();
    if ledger.dry {
        match d.estimate_fee().await {
            Ok(e) => {
                ledger.total += e.overall_fee;
                ui::row("deploy", name, &format!("at {} (estimated fee {})", hexf(addr), strk(e.overall_fee)));
            }
            Err(e) => ui::row("deploy", name, &format!("fee estimate failed: {}", net::explain_revert(&format!("{e:?}"), &[abi]))),
        }
        finish_plan(&ledger);
        return Ok(());
    }
    let sent = net::retry_stale(|| d.send()).await.map_err(|e| {
        let msg = format!("{e:?}");
        anyhow!("deploying {name} failed: {}", net::explain_revert(&msg, &[abi]))
    })?;
    let r = net::wait(&client, sent.transaction_hash).await.map_err(|e| anyhow!("{}", net::explain_revert(&e.to_string(), &[abi])))?;
    let fee = ledger.paid(&r.receipt);
    let alias = net::call(&client, addr, "__hd_alias", vec![]).await.map_err(|e| anyhow!("__hd_alias: {e}")).and_then(|r| u256_of(&r))?;
    let alias = Address::from_word(alias.into());

    // Constructor events.
    let names_out = Names::empty();
    let evs: Vec<String> = r.receipt.events().iter().filter(|e| e.from_address == addr).map(|e| fmt_event(abi, &e.keys, &e.data, &names_out)).collect();

    ui::step("Deployed", &format!("{name} in {} transactions, fees {}", ledger.sent, strk(ledger.total)));
    ui::blank();
    ui::row("contract", name, &hexf(addr));
    ui::row("", "evm address", &format!("{} (address(this) inside the contract)", alias.to_checksum(None)));
    ui::row("", "class", &hexf(class));
    ui::row("", "registry", &hexf(reg));
    ui::row("", "tx", &format!("{} (fee {fee})", hexf(sent.transaction_hash)));
    for e in &evs {
        ui::row("", "event", e);
    }
    if let Some(l) = net.link("contract", addr) {
        ui::row("explorer", "", &l);
    }
    record(
        out,
        &net,
        serde_json::json!({"address": hexf(addr), "evm_address": alias.to_checksum(None), "class_hash": hexf(class), "registry": hexf(reg), "tx": hexf(sent.transaction_hash), "block": r.block.block_number()}),
    )?;
    ui::blank();
    if let Some((n, sig)) = b.lowered.entries.first() {
        ui::hint(&format!("typed entry points, e.g. `{n}` for {sig}: callable from starknet.js, sncast and explorers with the class ABI"));
    }
    ui::hint(&format!("call it: hyperdrive call <file.sol> \"<function>(<args>)\" --network {}", net.key));
    Ok(())
}

fn finish_plan(ledger: &Ledger) {
    ui::blank();
    ui::step("Dry run", &format!("nothing sent; estimated fees so far {}", strk(ledger.total)));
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
    let (text, value) = abi::split_value(a.call)?;
    let names = starknet_names(&client, reg, &text, addr).await?;
    let c = abi::encode_call(abi, &text, &names)?;
    // `__evm_call(calldata: Span<felt252>)`: the Span is length-prefixed.
    let enc = hd_cairo::run::encode_bytes(&c.calldata);
    let mut calldata = vec![Felt::from(enc.len() as u64)];
    calldata.extend(enc);
    let sig = c.func.signature();

    let Some(spec) = a.account else {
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

    let chain_id = net::call_chain_id(&client, &net).await?;
    let (acct, who) = net::account(&spec, &net, &client, chain_id).await?;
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

/// The result of the call into `at` in an invocation tree.
fn find_result(inv: &FunctionInvocation, at: Felt) -> Option<Vec<Felt>> {
    if inv.contract_address == at {
        return Some(inv.result.clone());
    }
    inv.calls.iter().find_map(|c| find_result(c, at))
}
