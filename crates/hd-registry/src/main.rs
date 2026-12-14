//! `hdreg`: the registry owner's tool.
//!
//! The catalog (registry/catalog.toml) says which Ethereum contracts the
//! registry tracks. `sync` rebuilds each with `hyperdrive verify` (and runs
//! its scenario, if registry/scenarios/<slug>.scenario exists) into
//! registry/out/<slug>/result.json; `deploy` and `attest` put the builds on
//! a Starknet network through `hyperdrive deploy` and `hyperdrive verify
//! --attest`, recording what they did in registry/state/<network>.json;
//! `site` turns all of it into the explorer's data (registry/SCHEMA.md);
//! `publish` builds the site and copies it to the web server.
//!
//! hdreg drives the `hyperdrive` binary ($HYPERDRIVE_BIN, else the one next
//! to hdreg, else on PATH); it holds no keys: accounts are hyperdrive's
//! (sncast accounts files, keystores, devnet).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use hd_registry::catalog::{self, Catalog, Entry, Local};
use hd_registry::site::{self, SyncResult};
use hd_registry::sourcify;
use hd_registry::state::{Attested, Deployed, NetworkState};
use serde_json::{Value, json};

#[derive(Parser)]
#[command(name = "hdreg", version, about = "Manage the hyperdrive contract registry")]
struct Cli {
    /// The registry directory (holds catalog.toml). Default: ./registry, or the nearest parent's.
    #[arg(long, global = true, value_name = "DIR")]
    registry: Option<PathBuf>,
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(clap::Args, Clone)]
struct Acct {
    /// sncast account name, or `devnet` / `devnet:N`.
    #[arg(long)]
    account: Option<String>,
    /// sncast accounts file (default ~/.starknet_accounts/starknet_open_zeppelin_accounts.json).
    #[arg(long)]
    accounts_file: Option<PathBuf>,
    /// Encrypted keystore (password in STARKNET_KEYSTORE_PASSWORD); with --address.
    #[arg(long)]
    keystore: Option<PathBuf>,
    #[arg(long)]
    address: Option<String>,
}

impl Acct {
    fn args(&self) -> Vec<String> {
        let mut v = Vec::new();
        let mut push = |k: &str, x: Option<String>| {
            if let Some(x) = x {
                v.push(k.to_string());
                v.push(x);
            }
        };
        push("--account", self.account.clone());
        push("--accounts-file", self.accounts_file.as_ref().map(|p| p.display().to_string()));
        push("--keystore", self.keystore.as_ref().map(|p| p.display().to_string()));
        push("--address", self.address.clone());
        v
    }
}

#[derive(clap::Args, Clone)]
struct Which {
    /// A contract's slug.
    slug: Option<String>,
    /// Every contract in the catalog.
    #[arg(long)]
    all: bool,
}

#[derive(Subcommand)]
enum Cmd {
    /// Add an Ethereum contract to the catalog from Sourcify.
    ///
    /// Prefills the catalog entry (registry/catalog.toml) from Sourcify.
    Add {
        address: String,
        #[arg(long, default_value_t = 1)]
        chain: u64,
        #[arg(long)]
        slug: Option<String>,
        #[arg(long)]
        name: Option<String>,
        #[arg(long, default_value = "")]
        protocol: String,
        #[arg(long, default_value = "")]
        kind: String,
        #[arg(long, default_value = "")]
        description: String,
    },
    /// Fetch, check, build, and benchmark catalog contracts.
    ///
    /// Runs `hyperdrive verify` and the contract's scenario, if any, and writes
    /// registry/out/<slug>/result.json.
    Sync {
        #[command(flatten)]
        which: Which,
        /// Reuse sources fetched earlier (registry/work/<slug>).
        #[arg(long)]
        offline: bool,
        /// Skip the scenario's test and bench runs.
        #[arg(long)]
        no_scenario: bool,
    },
    /// Deploy built contracts (skips already-live deployments).
    ///
    /// Runs `hyperdrive deploy` for each contract the network does not run yet.
    Deploy {
        #[command(flatten)]
        which: Which,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
        /// Estimate the fees (`hyperdrive deploy --dry-run`); send nothing.
        #[arg(long)]
        dry_run: bool,
    },
    /// Estimate declaration and deployment fees (dry run).
    ///
    /// Per contract: the declarations and the deployment (with its init call),
    /// from fee estimates only. Sends nothing.
    #[command(after_help = "Example:\n  hdreg plan --network sepolia --account me      every built contract (or name one)")]
    Plan {
        /// A contract's slug (default: every contract).
        slug: Option<String>,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
        /// Also write the plan as JSON here.
        #[arg(long, value_name = "FILE")]
        json: Option<PathBuf>,
    },
    /// Deploy the HdAttestations contract on a network.
    ///
    /// Once per network; the account becomes its owner.
    Registry {
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Rebuild, verify, and attest deployments on-chain.
    ///
    /// Runs `hyperdrive verify --attest`: rebuild, compare class hashes, record
    /// the result in HdAttestations.
    Attest {
        #[command(flatten)]
        which: Which,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Feature (or --off unfeature) an attestation on-chain.
    ///
    /// Owner only. Acts on the contract's latest attestation.
    Feature {
        slug: String,
        #[arg(long)]
        off: bool,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Revoke an attestation on-chain with a reason.
    ///
    /// Owner only. Acts on the latest attestation, or the one given by --id.
    Revoke {
        slug: String,
        #[arg(long)]
        id: Option<u64>,
        #[arg(long, default_value = "")]
        reason: String,
        #[arg(long)]
        undo: bool,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Show build, deploy, and attestation status for all contracts.
    ///
    /// One table, with what needs attention.
    Status {
        #[arg(long, default_value = "sepolia")]
        network: String,
    },
    /// Generate static JSON data for the explorer.
    ///
    /// Writes index.json and contracts/<slug>.json, as registry/SCHEMA.md describes.
    Site {
        /// Default: <registry>/site/data.
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long, default_value = "sepolia")]
        network: String,
        /// Mark the data as a sample (the site shows a banner).
        #[arg(long)]
        sample: bool,
    },
    /// Build and deploy the explorer site.
    ///
    /// Writes the site data, builds the site (registry/site/build.py) and
    /// rsyncs dist/ to the web server.
    Publish {
        #[arg(long, default_value = "sepolia")]
        network: String,
        /// rsync destination (default $HDREG_REMOTE, else apps-box:/var/www/hyperdrive).
        #[arg(long)]
        remote: Option<String>,
        /// Print the commands; run nothing.
        #[arg(long)]
        dry_run: bool,
    },
}

/// Where `publish` copies the built site (override: --remote or $HDREG_REMOTE).
const DEFAULT_REMOTE: &str = "apps-box:/var/www/hyperdrive";

fn main() {
    let cli = Cli::parse();
    match run(cli) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("error: {e:#}");
            std::process::exit(3);
        }
    }
}

fn registry_dir(given: Option<PathBuf>) -> Result<PathBuf> {
    if let Some(d) = given {
        return Ok(d);
    }
    let mut dir = Some(std::env::current_dir()?);
    while let Some(d) = dir {
        if d.join("registry/catalog.toml").exists() {
            return Ok(d.join("registry"));
        }
        if d.join("catalog.toml").exists() && d.file_name().is_some_and(|n| n == "registry") {
            return Ok(d);
        }
        dir = d.parent().map(Path::to_path_buf);
    }
    Ok(PathBuf::from("registry"))
}

fn run(cli: Cli) -> Result<bool> {
    let reg = registry_dir(cli.registry)?;
    let catalog_path = reg.join("catalog.toml");
    let load = || Catalog::load(&catalog_path);
    match cli.cmd {
        Cmd::Add { address, chain, slug, name, protocol, kind, description } => add(&catalog_path, &address, chain, slug, name, protocol, kind, description),
        Cmd::Sync { which, offline, no_scenario } => {
            let c = load()?;
            let mut ok = true;
            for e in c.select(which.slug.as_deref(), which.all)? {
                ok &= sync(&reg, e, offline, no_scenario)?;
            }
            Ok(ok)
        }
        Cmd::Deploy { which, network, acct, dry_run } => {
            let c = load()?;
            let slugs: Vec<String> = match (which.slug, which.all) {
                (Some(s), false) => vec![s],
                (None, true) => c.slugs().into_iter().map(String::from).collect(),
                _ => bail!("name one contract (a slug) or pass --all"),
            };
            let mut ok = true;
            for s in &slugs {
                ok &= deploy_slug(&reg, &c, s, &network, &acct, dry_run, &mut Vec::new())?;
            }
            Ok(ok)
        }
        Cmd::Plan { slug, network, acct, json } => {
            let c = load()?;
            let (sel, locals): (Vec<&Entry>, Vec<&Local>) = match slug.as_deref().and_then(|s| c.local(s)) {
                Some(l) => (Vec::new(), vec![l]),
                None if slug.is_some() => (c.select(slug.as_deref(), false)?, Vec::new()),
                None => (c.select(None, true)?, c.locals.iter().collect()),
            };
            plan(&reg, &c, &sel, &locals, &network, &acct, json.as_deref())
        }
        Cmd::Registry { network, acct } => registry(&reg, &network, &acct),
        Cmd::Attest { which, network, acct } => {
            let c = load()?;
            let mut ok = true;
            for e in c.select(which.slug.as_deref(), which.all)? {
                ok &= attest(&reg, e, &network, &acct)?;
            }
            Ok(ok)
        }
        Cmd::Feature { slug, off, network, acct } => {
            load()?.get(&slug)?;
            let id = attestation_id(&reg, &slug, &network, None)?;
            let mut a = vec!["attestations".into(), "feature".into(), id.to_string(), "--network".into(), network.clone()];
            if off {
                a.push("--off".into());
            }
            a.extend(acct.args());
            Ok(hyperdrive(&a)?.status.success())
        }
        Cmd::Revoke { slug, id, reason, undo, network, acct } => {
            load()?.get(&slug)?;
            let id = attestation_id(&reg, &slug, &network, id)?;
            let mut a = vec!["attestations".into(), "revoke".into(), id.to_string(), "--reason".into(), reason, "--network".into(), network.clone()];
            if undo {
                a.push("--undo".into());
            }
            a.extend(acct.args());
            Ok(hyperdrive(&a)?.status.success())
        }
        Cmd::Site { out, network, sample } => {
            let out = out.unwrap_or_else(|| reg.join("site").join("data"));
            write_site(&reg, &load()?, &network, &out, sample)?;
            Ok(true)
        }
        Cmd::Status { network } => status(&reg, &load()?, &network),
        Cmd::Publish { network, remote, dry_run } => {
            let remote = remote.or_else(|| std::env::var("HDREG_REMOTE").ok()).unwrap_or_else(|| DEFAULT_REMOTE.to_string());
            publish(&reg, &load()?, &network, &remote, dry_run)
        }
    }
}

// ---------------------------------------------------------------- hyperdrive

fn hyperdrive_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("HYPERDRIVE_BIN") {
        return PathBuf::from(p);
    }
    if let Ok(me) = std::env::current_exe() {
        let sib = me.with_file_name(format!("hyperdrive{}", std::env::consts::EXE_SUFFIX));
        if sib.exists() {
            return sib;
        }
    }
    PathBuf::from("hyperdrive")
}

/// Run hyperdrive with stderr shown (progress, errors); stdout captured.
fn hyperdrive(args: &[String]) -> Result<std::process::Output> {
    let bin = hyperdrive_bin();
    eprintln!("  $ hyperdrive {}", args.iter().map(|a| if a.contains(' ') || a.is_empty() { format!("{a:?}") } else { a.clone() }).collect::<Vec<_>>().join(" "));
    Command::new(&bin)
        .args(args)
        .stderr(std::process::Stdio::inherit())
        .output()
        .with_context(|| format!("running {} (set HYPERDRIVE_BIN)", bin.display()))
}

/// Run hyperdrive and parse its stdout as JSON (null when it printed none).
fn hyperdrive_json(args: &[String]) -> Result<(bool, Value)> {
    let out = hyperdrive(args)?;
    let v = serde_json::from_slice(&out.stdout).unwrap_or(Value::Null);
    Ok((out.status.success(), v))
}

fn hyperdrive_version() -> Value {
    let out = Command::new(hyperdrive_bin()).arg("--version").output();
    let v = out.ok().map(|o| String::from_utf8_lossy(&o.stdout).trim().trim_start_matches("hyperdrive ").to_string());
    json!({ "version": v, "commit": Value::Null })
}

// ---------------------------------------------------------------- time

/// RFC 3339 UTC, from the system clock.
fn now() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    rfc3339(secs)
}

fn rfc3339(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    // Howard Hinnant's civil_from_days.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z", rem / 3600, rem % 3600 / 60, rem % 60)
}

// ---------------------------------------------------------------- add

#[allow(clippy::too_many_arguments)]
fn add(path: &Path, address: &str, chain: u64, slug: Option<String>, name: Option<String>, protocol: String, kind: String, description: String) -> Result<bool> {
    let c = if path.exists() { Catalog::load(path)? } else { Catalog::default() };
    let address = sourcify::checksum(address)?;
    if let Some(e) = c.find_address(chain, &address) {
        bail!("{address} is already in the catalog as `{}`", e.slug);
    }
    eprintln!("  fetching {address} (chain {chain}) from Sourcify");
    let v = sourcify::fetch(chain, &address)?;
    let name = name.unwrap_or_else(|| v.target_name.clone());
    let slug = slug.unwrap_or_else(|| catalog::slugify(&name));
    if c.contracts.iter().any(|e| e.slug == slug) {
        bail!("slug `{slug}` is taken; pass --slug");
    }
    let mut notes = format!("Sourcify {:?} match, solc {}, {}", v.matched, v.solc, v.compilation_target()).to_lowercase();
    if v.is_proxy {
        notes.push_str(&format!("; a proxy: implementation(s) {}", v.implementations.join(", ")));
    }
    let e = Entry {
        slug: slug.clone(),
        name,
        protocol,
        kind,
        description,
        chain,
        address: address.clone(),
        proxy: None,
        featured: false,
        notes,
        args: String::new(),
        init: String::new(),
        setup: Vec::new(),
        after: Vec::new(),
        integration: String::new(),
        undeployable: String::new(),
        not_launched: String::new(),
        solc: None,
        headline: None,
        acknowledge: Default::default(),
        config: String::new(),
        survey: None,
        license: None,
    };
    let mut text = std::fs::read_to_string(path).unwrap_or_else(|_| "# hyperdrive registry catalog: see crates/hd-registry (hdreg).\n".into());
    text.push_str(&catalog::block(&e));
    let parsed: Catalog = toml::from_str(&text).context("the catalog would not parse after adding")?;
    parsed.validate()?;
    std::fs::write(path, text)?;
    println!("added `{slug}` ({}) to {}", e.notes, path.display());
    if v.is_proxy {
        println!("note: {address} is a proxy; the logic is in its implementation, add that with `--name` and set `proxy = \"{address}\"` on it");
    }
    Ok(true)
}

// ---------------------------------------------------------------- sync

fn work_dir(reg: &Path, slug: &str) -> PathBuf {
    reg.join("work").join(slug)
}

/// registry/configs/<slug>.toml: the hyperdrive.toml the catalog gives the contract (absent when empty).
fn config_file(reg: &Path, e: &Entry) -> Result<Option<PathBuf>> {
    let p = reg.join("configs").join(format!("{}.toml", e.slug));
    let text = e.hyperdrive_toml();
    if text.is_empty() {
        let _ = std::fs::remove_file(&p);
        return Ok(None);
    }
    std::fs::create_dir_all(p.parent().unwrap())?;
    std::fs::write(&p, format!("# Generated by `hdreg sync` from registry/catalog.toml ({}). Edit the catalog, not this file.\n{text}", e.slug))?;
    Ok(Some(p))
}

fn verify_args(reg: &Path, e: &Entry, offline: bool) -> Result<Vec<String>> {
    let work = std::path::absolute(work_dir(reg, &e.slug))?;
    let mut a = vec!["verify".into(), e.address.clone(), "--chain".into(), e.chain.to_string(), "--dir".into(), work.display().to_string(), "--json".into()];
    if let Some(c) = config_file(reg, e)? {
        a.push("--config".into());
        a.push(std::path::absolute(c)?.display().to_string());
    }
    if let Some(v) = &e.solc {
        a.push("--build-solc".into());
        a.push(v.clone());
    }
    if offline {
        a.push("--offline".into());
    }
    Ok(a)
}

fn sync(reg: &Path, e: &Entry, offline: bool, no_scenario: bool) -> Result<bool> {
    eprintln!("\n== {} ({} on chain {})", e.slug, e.address, e.chain);
    let offline = offline && work_dir(reg, &e.slug).join(sourcify::META_FILE).exists();
    let (_, verify) = hyperdrive_json(&verify_args(reg, e, offline)?)?;
    let mut r = SyncResult { synced_at: now(), ..Default::default() };
    if verify.is_null() {
        r.error = Some("hyperdrive verify could not run (see its output above)".into());
    }
    r.verify = verify;
    // The scenario: registry/scenarios/<slug>.scenario, run next to the target source.
    let scen = reg.join("scenarios").join(format!("{}.scenario", e.slug));
    if r.built() && scen.exists() && !no_scenario {
        let target = r.verify.pointer("/ethereum/compilation_target").and_then(Value::as_str).unwrap_or_default();
        let path = target.rsplit_once(':').map(|(p, _)| p).unwrap_or(target);
        let sol = work_dir(reg, &e.slug).join(sourcify::source_path(path)?);
        let here = sol.with_extension("scenario");
        std::fs::copy(&scen, &here)?;
        let solc = r.verify.pointer("/build/solc").and_then(Value::as_str).unwrap_or_default().to_string();
        let h = here.display().to_string();
        let (_, t) = hyperdrive_json(&["--solc".into(), solc.clone(), "test".into(), h.clone(), "--json".into()])?;
        let (_, b) = hyperdrive_json(&["--solc".into(), solc, "bench".into(), h, "--json".into()])?;
        r.scenario = Some(format!("scenarios/{}.scenario", e.slug));
        r.tests = t;
        r.bench = b;
    }
    r.save(reg, &e.slug)?;
    let line = match r.failure() {
        Some(f) => format!("FAILING: {}", f.lines().next().unwrap_or_default()),
        None => {
            let cs = r.verify.pointer("/build/classes").and_then(Value::as_array).cloned().unwrap_or_default();
            let felts: Vec<String> = cs.iter().map(|c| c["casm_felts"].to_string()).collect();
            let tests = match r.tests_pass() {
                Some(true) => ", scenario matches the EVM",
                Some(false) => ", SCENARIO MISMATCH",
                None => "",
            };
            format!("builds: {} class(es) ({} CASM felts), main {}{tests}", cs.len(), felts.join(" + "), r.main_class().unwrap_or("?"))
        }
    };
    println!("{:<28} {line}", e.slug);
    Ok(r.failure().is_none() && r.tests_pass() != Some(false))
}

// ---------------------------------------------------------------- deploy

/// Is the contract at `address` this build (verify against the chain)?
fn on_chain_match(reg: &Path, e: &Entry, address: &str, network: &str) -> Result<Value> {
    let mut a = verify_args(reg, e, true)?;
    a.extend(["--starknet".into(), address.into(), "--network".into(), network.into()]);
    Ok(hyperdrive_json(&a)?.1)
}

/// `hyperdrive deploy` for a synced contract: its arguments, the project
/// directory and the contract name. In the catalog's `args` and `init`,
/// `$<slug>` references become the Starknet addresses in `refs`;
/// `$deployer` passes through (hyperdrive resolves it).
fn deploy_command(reg: &Path, e: &Entry, r: &SyncResult, network: &str, acct: &Acct, refs: &BTreeMap<String, String>) -> Result<(Vec<String>, PathBuf, String)> {
    let target = r.verify.pointer("/ethereum/compilation_target").and_then(Value::as_str).unwrap_or_default();
    let (path, name) = target.rsplit_once(':').context("no compilation target")?;
    let work = std::path::absolute(work_dir(reg, &e.slug))?;
    let sol = work.join(sourcify::source_path(path)?);
    let solc = r.verify.pointer("/build/solc").and_then(Value::as_str).unwrap_or_default().to_string();
    let mut a = vec!["--solc".into(), solc, "deploy".into(), sol.display().to_string(), "-c".into(), name.into(), "--network".into(), network.into()];
    if !e.args.is_empty() {
        a.extend(["--args".into(), catalog::substitute(&e.args, refs)]);
    }
    if !e.init.is_empty() {
        a.extend(["--init".into(), catalog::substitute(&e.init, refs)]);
    }
    a.extend(acct.args());
    Ok((a, work, name.to_string()))
}

/// The Solidity source of a slug's deployment: (solc, file, contract name).
fn source_of(reg: &Path, c: &Catalog, slug: &str) -> Result<(Option<String>, PathBuf, String)> {
    if let Some(l) = c.local(slug) {
        return Ok((l.solc.clone(), std::path::absolute(reg.join(&l.source))?, l.contract.clone()));
    }
    let r = SyncResult::load(reg, slug).with_context(|| format!("run `hdreg sync {slug}` first"))?;
    let tgt = r.verify.pointer("/ethereum/compilation_target").and_then(Value::as_str).unwrap_or_default();
    let (path, name) = tgt.rsplit_once(':').context("no compilation target")?;
    let sol = std::path::absolute(work_dir(reg, slug))?.join(sourcify::source_path(path)?);
    let solc = r.verify.pointer("/build/solc").and_then(Value::as_str).map(String::from);
    Ok((solc, sol, name.to_string()))
}

/// One `setup` or `after` line, `$<slug>: call(...)`: `hyperdrive invoke`
/// on that slug's deployment, with `$<slug>` in the call replaced.
fn call_line(reg: &Path, c: &Catalog, line: &str, network: &str, acct: &Acct, refs: &BTreeMap<String, String>) -> Result<bool> {
    let (slug, call) = catalog::split_call(line).with_context(|| format!("`{line}`: expected `$<slug>: call(...)`"))?;
    let at = refs.get(slug).with_context(|| format!("`{line}`: `${slug}` is not deployed"))?;
    let abi = catalog::call_abi(line).unwrap_or(slug);
    let (solc, sol, name) = source_of(reg, c, abi).with_context(|| format!("`{line}`"))?;
    let mut a = Vec::new();
    if let Some(v) = solc {
        a.extend(["--solc".into(), v]);
    }
    a.extend(["invoke".into(), sol.display().to_string(), "-c".into(), name, "--at".into(), at.clone(), "--network".into(), network.into()]);
    a.extend(acct.args());
    a.push(catalog::substitute(call, refs));
    Ok(hyperdrive(&a)?.status.success())
}

/// The HdRegistry `hyperdrive deploy` uses on `network`
/// ($HD_NETWORKS_FILE, else ~/.hyperdrive/networks.toml); None when it
/// would deploy a new one.
fn network_registry(network: &str) -> Option<String> {
    let path = std::env::var_os("HD_NETWORKS_FILE")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".hyperdrive").join("networks.toml")))?;
    let t: toml::Table = toml::from_str(&std::fs::read_to_string(path).ok()?).ok()?;
    t.get("networks")?.get(network)?.get("registry")?.as_str().map(String::from)
}

/// The recorded deployment of `slug` on `network`, if it is on the
/// registry `hyperdrive deploy` uses there: a deployment on another
/// HdRegistry (an earlier one, archived) does not count.
fn live(reg: &Path, network: &str, slug: &str) -> Result<Option<Deployed>> {
    let st = NetworkState::load(reg, network)?;
    let Some(d) = st.contracts.get(slug).cloned() else { return Ok(None) };
    match (&d.registry, network_registry(network)) {
        (None, _) => Ok(Some(d)),
        (Some(a), Some(b)) if same_felt(a, &b) => Ok(Some(d)),
        _ => Ok(None),
    }
}

fn same_felt(a: &str, b: &str) -> bool {
    let n = |s: &str| s.trim_start_matches("0x").trim_start_matches('0').to_ascii_lowercase();
    n(a) == n(b)
}

/// Sends the `after` lines of `slug` that the state does not record as
/// done, recording each one that succeeds.
#[allow(clippy::too_many_arguments)]
fn run_after(reg: &Path, c: &Catalog, slug: &str, after: &[String], network: &str, acct: &Acct, dry_run: bool, stack: &mut Vec<String>) -> Result<bool> {
    for line in after {
        let done = NetworkState::load(reg, network)?.contracts.get(slug).is_some_and(|d| d.wired.contains(line));
        if done {
            eprintln!("  after (done): {line}");
            continue;
        }
        if dry_run {
            eprintln!("  after (not estimated in a dry run): {line}");
            continue;
        }
        let refs = resolve_refs(reg, c, slug, &[line.as_str()], network, acct, false, stack)?;
        if !call_line(reg, c, line, network, acct, &refs)? {
            println!("{slug:<28} AFTER FAILED: {line}");
            return Ok(false);
        }
        let mut st = NetworkState::load(reg, network)?;
        if let Some(d) = st.contracts.get_mut(slug) {
            d.wired.push(line.clone());
        }
        st.save(reg)?;
        println!("{slug:<28} after: {line}");
    }
    Ok(true)
}

/// Deploy a catalog contract or a local.
fn deploy_slug(reg: &Path, c: &Catalog, slug: &str, network: &str, acct: &Acct, dry_run: bool, stack: &mut Vec<String>) -> Result<bool> {
    match c.local(slug) {
        Some(l) => deploy_local(reg, c, l, network, acct, dry_run, stack),
        None => deploy(reg, c, c.get(slug)?, network, acct, dry_run, stack),
    }
}

/// The project directory of a source (nearest parent with hyperdrive.toml
/// or foundry.toml), where `hyperdrive deploy` writes out/.
fn project_root(sol: &Path) -> PathBuf {
    let mut d = sol.parent();
    while let Some(x) = d {
        if x.join("hyperdrive.toml").exists() || x.join("foundry.toml").exists() {
            return x.to_path_buf();
        }
        d = x.parent();
    }
    sol.parent().map(Path::to_path_buf).unwrap_or_default()
}

/// `hyperdrive deploy` for a local.
fn local_command(reg: &Path, l: &Local, network: &str, acct: &Acct, refs: &BTreeMap<String, String>) -> Result<(Vec<String>, PathBuf)> {
    let sol = std::path::absolute(reg.join(&l.source))?;
    if !sol.exists() {
        bail!("{}: {} not found", l.slug, sol.display());
    }
    let mut a = Vec::new();
    if let Some(v) = &l.solc {
        a.extend(["--solc".into(), v.clone()]);
    }
    a.extend(["deploy".into(), sol.display().to_string(), "-c".into(), l.contract.clone(), "--network".into(), network.into()]);
    if !l.args.is_empty() {
        a.extend(["--args".into(), catalog::substitute(&l.args, refs)]);
    }
    if !l.init.is_empty() {
        a.extend(["--init".into(), catalog::substitute(&l.init, refs)]);
    }
    a.extend(acct.args());
    Ok((a, project_root(&sol)))
}

fn deploy_local(reg: &Path, c: &Catalog, l: &Local, network: &str, acct: &Acct, dry_run: bool, stack: &mut Vec<String>) -> Result<bool> {
    eprintln!("\n== deploy {} (local: {}) to {network}", l.slug, l.source);
    if let Some(d) = live(reg, network, &l.slug)? {
        println!("{:<28} already deployed at {}", l.slug, d.address);
        return run_after(reg, c, &l.slug, &l.after, network, acct, dry_run, stack);
    }
    let refs = resolve_refs(reg, c, &l.slug, &[&l.args, &l.init], network, acct, dry_run, stack)?;
    let (mut a, root) = local_command(reg, l, network, acct, &refs)?;
    if dry_run {
        a.push("--dry-run".into());
        let ok = hyperdrive(&a)?.status.success();
        run_after(reg, c, &l.slug, &l.after, network, acct, true, stack)?;
        return Ok(ok);
    }
    if !hyperdrive(&a)?.status.success() {
        println!("{:<28} DEPLOY FAILED (see above)", l.slug);
        return Ok(false);
    }
    let d = recorded_deployment(&root.join("out").join(&l.contract), network)?;
    let mut st = NetworkState::load(reg, network)?;
    if let Some(r) = &d.registry {
        st.hd_registry = Some(r.clone());
    }
    println!("{:<28} deployed at {} (class {})", l.slug, d.address, d.class_hash);
    st.contracts.insert(l.slug.clone(), d);
    st.save(reg)?;
    run_after(reg, c, &l.slug, &l.after, network, acct, false, stack)
}

/// The deployment `hyperdrive deploy` recorded in `<out>/deployments.json` for `network`.
fn recorded_deployment(out: &Path, network: &str) -> Result<Deployed> {
    let rec_path = out.join("deployments.json");
    let rec: Value = serde_json::from_str(&std::fs::read_to_string(&rec_path).with_context(|| format!("reading {}", rec_path.display()))?)?;
    let rec = rec.get(network).with_context(|| format!("no `{network}` deployment in {}", rec_path.display()))?;
    let s = |k: &str| rec.get(k).and_then(Value::as_str).map(String::from);
    Ok(Deployed {
        address: s("address").context("deployment has no address")?,
        evm_address: s("evm_address"),
        class_hash: s("class_hash").unwrap_or_default(),
        deploy_tx: s("tx"),
        deploy_block: rec.get("block").and_then(Value::as_u64),
        registry: s("registry"),
        deployed_at: Some(now()),
        attestations: Vec::new(),
        wired: Vec::new(),
    })
}

/// Where an EVM address stands in for a `$<slug>` that is not deployed, in a dry run.
const NOT_DEPLOYED: &str = "0x00000000000000000000000000000000000000de";

/// The Starknet addresses of the contracts `texts` refer to (`$<slug>`;
/// `owner` is the contract they belong to). A real deployment deploys
/// them first; a dry run puts NOT_DEPLOYED in their place (their calls
/// then fail the estimate).
#[allow(clippy::too_many_arguments)]
fn resolve_refs(reg: &Path, c: &Catalog, owner: &str, texts: &[&str], network: &str, acct: &Acct, dry_run: bool, stack: &mut Vec<String>) -> Result<BTreeMap<String, String>> {
    let mut map = BTreeMap::new();
    let mut all: Vec<String> = Vec::new();
    for t in texts {
        let target = catalog::split_call(t).map(|(s, _)| s.to_string());
        for r in target.into_iter().chain(catalog::references(t)) {
            if !all.contains(&r) {
                all.push(r);
            }
        }
    }
    for r in all {
        if stack.contains(&r) {
            bail!("{owner}: `${r}` refers back to a contract being deployed ({})", stack.join(" -> "));
        }
        let addr = match live(reg, network, &r)?.map(|d| d.address) {
            Some(a) => a,
            None if dry_run => {
                eprintln!("  `${r}` is not deployed on {network}: the estimate uses {NOT_DEPLOYED} in its place");
                NOT_DEPLOYED.to_string()
            }
            None => {
                eprintln!("  {owner} needs `{r}`: deploying it first");
                stack.push(owner.to_string());
                let ok = deploy_slug(reg, c, &r, network, acct, false, stack)?;
                stack.pop();
                match live(reg, network, &r)? {
                    Some(d) if ok => d.address,
                    _ => bail!("{owner}: needs `{r}`, which did not deploy"),
                }
            }
        };
        map.insert(r, addr);
    }
    Ok(map)
}

fn deploy(reg: &Path, c: &Catalog, e: &Entry, network: &str, acct: &Acct, dry_run: bool, stack: &mut Vec<String>) -> Result<bool> {
    eprintln!("\n== deploy {} to {network}", e.slug);
    let Some(r) = SyncResult::load(reg, &e.slug) else { bail!("{}: run `hdreg sync {}` first", e.slug, e.slug) };
    if let Some(f) = r.failure() {
        println!("{:<28} skipped: {f}", e.slug);
        return Ok(false);
    }
    if !e.undeployable.is_empty() {
        println!("{:<28} skipped: not deployable on its own: {}", e.slug, e.undeployable);
        return Ok(true);
    }
    if !e.not_launched.is_empty() {
        println!("{:<28} skipped: not launched: {}", e.slug, e.not_launched);
        return Ok(true);
    }
    let main = r.main_class().context("no main class in the result")?.to_string();
    if let Some(d) = live(reg, network, &e.slug)?
        && d.class_hash == main
    {
        let v = on_chain_match(reg, e, &d.address, network)?;
        if v.pointer("/starknet/match") == Some(&Value::Bool(true)) {
            println!("{:<28} already deployed at {} (class {main}, verdict {})", e.slug, d.address, v["verdict"].as_str().unwrap_or("?"));
            return run_after(reg, c, &e.slug, &e.after, network, acct, dry_run, stack);
        }
        eprintln!("  recorded deployment {} does not run this build ({}); deploying again", d.address, v["message"].as_str().unwrap_or(""));
    }
    let mut texts: Vec<&str> = vec![&e.args, &e.init];
    texts.extend(e.setup.iter().map(String::as_str));
    let refs = resolve_refs(reg, c, &e.slug, &texts, network, acct, dry_run, stack)?;
    for line in &e.setup {
        if dry_run {
            eprintln!("  setup (not estimated in a dry run): {line}");
            continue;
        }
        if !call_line(reg, c, line, network, acct, &refs)? {
            println!("{:<28} SETUP FAILED: {line}", e.slug);
            return Ok(false);
        }
    }
    let mut st = NetworkState::load(reg, network)?;
    let (mut a, work, name) = deploy_command(reg, e, &r, network, acct, &refs)?;
    let name = name.as_str();
    if dry_run {
        a.push("--dry-run".into());
        let ok = hyperdrive(&a)?.status.success();
        run_after(reg, c, &e.slug, &e.after, network, acct, true, stack)?;
        return Ok(ok);
    }
    if !hyperdrive(&a)?.status.success() {
        println!("{:<28} DEPLOY FAILED (see above)", e.slug);
        return Ok(false);
    }
    // hyperdrive deploy records out/<Name>/deployments.json, keyed by network.
    let d = recorded_deployment(&work.join("out").join(name), network)?;
    let v = on_chain_match(reg, e, &d.address, network)?;
    if let Some(c) = v.pointer("/starknet/chain_id").and_then(Value::as_str) {
        st.chain_id = Some(c.to_string());
    }
    if let Some(r) = &d.registry {
        st.hd_registry = Some(r.clone());
    }
    // The on-chain class equals this build; the verdict says whether that
    // build is a verification ("match") or used another solc ("built").
    let matched = v.pointer("/starknet/match") == Some(&Value::Bool(true));
    let verdict = v["verdict"].as_str().unwrap_or("?");
    println!(
        "{:<28} deployed at {} (class {}){}",
        e.slug,
        d.address,
        d.class_hash,
        if matched { format!(", on-chain class equals the build (verdict {verdict})") } else { format!(", BUT THE ON-CHAIN CLASS DIFFERS (verdict {verdict})") }
    );
    st.contracts.insert(e.slug.clone(), d);
    st.save(reg)?;
    if !matched {
        return Ok(false);
    }
    run_after(reg, c, &e.slug, &e.after, network, acct, false, stack)
}

// ---------------------------------------------------------------- plan

/// FRI (10^-18 STRK) as STRK with 4 decimals.
fn strk(fri: u128) -> String {
    let r = (fri + 50_000_000_000_000) / 100_000_000_000_000; // ten-thousandths of a STRK, rounded
    format!("{}.{:04}", r / 10_000, r % 10_000)
}

/// One contract's line of the plan, from `hyperdrive deploy --dry-run --json`.
#[derive(Default)]
struct PlanRow {
    slug: String,
    /// Classes to declare / already declared.
    declare_new: usize,
    declared: usize,
    declare_fee: Option<u128>,
    deploy_fee: Option<u128>,
    /// Once-per-network steps this run would take (registry, precompiles).
    network_fee: Option<u128>,
    note: String,
}

fn plan(reg: &Path, c: &Catalog, entries: &[&Entry], locals: &[&Local], network: &str, acct: &Acct, json_out: Option<&Path>) -> Result<bool> {
    let mut rows = Vec::new();
    for l in locals {
        let mut row = PlanRow { slug: l.slug.clone(), ..Default::default() };
        if live(reg, network, &l.slug)?.is_some() {
            row.note = "deployed".into();
            rows.push(row);
            continue;
        }
        eprintln!("\n== plan {} (local) on {network}", l.slug);
        let refs = resolve_refs(reg, c, &l.slug, &[&l.args, &l.init], network, acct, true, &mut Vec::new())?;
        let (mut a, _) = local_command(reg, l, network, acct, &refs)?;
        a.extend(["--dry-run".into(), "--json".into()]);
        let (_, v) = hyperdrive_json(&a)?;
        plan_row(&mut row, &v, &refs);
        rows.push(row);
    }
    for e in entries {
        let mut row = PlanRow { slug: e.slug.clone(), ..Default::default() };
        let Some(r) = SyncResult::load(reg, &e.slug) else {
            row.note = "not synced: hdreg sync".into();
            rows.push(row);
            continue;
        };
        if let Some(f) = r.failure() {
            row.note = format!("does not build: {}", f.lines().next().unwrap_or_default().chars().take(60).collect::<String>());
            rows.push(row);
            continue;
        }
        if !e.undeployable.is_empty() {
            row.note = format!("not deployable on its own: {}", e.undeployable);
            rows.push(row);
            continue;
        }
        if !e.not_launched.is_empty() {
            row.note = format!("not launched: {}", e.not_launched);
            rows.push(row);
            continue;
        }
        eprintln!("\n== plan {} on {network}", e.slug);
        if live(reg, network, &e.slug)?.is_some_and(|d| Some(d.class_hash.as_str()) == r.main_class()) {
            row.note = "deployed".into();
            rows.push(row);
            continue;
        }
        let refs = resolve_refs(reg, c, &e.slug, &[&e.args, &e.init], network, acct, true, &mut Vec::new())?;
        let (mut a, _, _) = deploy_command(reg, e, &r, network, acct, &refs)?;
        a.extend(["--dry-run".into(), "--json".into()]);
        let (_, v) = hyperdrive_json(&a)?;
        plan_row(&mut row, &v, &refs);
        if !e.init.is_empty() && row.note.is_empty() {
            row.note = format!("deploy includes {}", e.init.split('(').next().unwrap_or_default());
        }
        if !e.after.is_empty() {
            let n = format!("then {} wiring call(s), not estimated", e.after.len());
            row.note = if row.note.is_empty() { n } else { format!("{}; {n}", row.note) };
        }
        rows.push(row);
    }
    let opt = |f: Option<u128>| f.map(strk).unwrap_or_else(|| "?".into());
    println!("\nDeployment plan for {network} (fee estimates in STRK; nothing sent)\n");
    println!("| contract | declare (new/declared) | declare fee | deploy fee | total | note |");
    println!("|---|---|---|---|---|---|");
    let (mut td, mut tp, mut n, mut unknown) = (0u128, 0u128, 0usize, 0usize);
    for r in &rows {
        if r.declare_fee.is_none() && r.deploy_fee.is_none() && r.declare_new + r.declared == 0 {
            println!("| {} | - | - | - | - | {} |", r.slug, r.note);
            continue;
        }
        n += 1;
        let total = r.declare_fee.zip(r.deploy_fee).map(|(a, b)| a + b);
        // Every estimated fee counts; a missing one makes the total a lower bound.
        td += r.declare_fee.unwrap_or(0);
        tp += r.deploy_fee.unwrap_or(0);
        if total.is_none() {
            unknown += 1;
        }
        println!("| {} | {}/{} | {} | {} | {} | {} |", r.slug, r.declare_new, r.declared, opt(r.declare_fee), opt(r.deploy_fee), opt(total), r.note);
    }
    let network_fee = rows.iter().filter_map(|r| r.network_fee).max().unwrap_or(0);
    println!("| **total ({n} contracts{})** | | {} | {} | {} | |", if unknown > 0 { format!(", {unknown} with a fee not estimated: the total is a lower bound") } else { String::new() }, strk(td), strk(tp), strk(td + tp));
    if network_fee > 0 {
        println!("\nOnce for the network (registry, precompile classes): {} STRK more.", strk(network_fee));
    }
    if let Some(p) = json_out {
        let s = |f: Option<u128>| f.map(|f| f.to_string());
        let rows: Vec<Value> = rows
            .iter()
            .map(|r| json!({ "slug": r.slug, "declare_new": r.declare_new, "declared": r.declared, "declare_fee": s(r.declare_fee), "deploy_fee": s(r.deploy_fee), "network_fee": s(r.network_fee), "note": r.note }))
            .collect();
        std::fs::write(p, serde_json::to_string_pretty(&json!({ "network": network, "generated_at": now(), "unit": "FRI", "rows": rows }))? + "\n")?;
        eprintln!("wrote {}", p.display());
    }
    Ok(unknown == 0)
}

/// Fills a plan row from `hyperdrive deploy --dry-run --json`.
fn plan_row(row: &mut PlanRow, v: &Value, refs: &BTreeMap<String, String>) {
    let Some(steps) = v["steps"].as_array() else {
        row.note = "hyperdrive deploy --dry-run failed (see its output)".into();
        return;
    };
    let fee = |s: &Value| s["fee"].as_str().and_then(|f| f.parse::<u128>().ok());
    let sum = |it: &mut dyn Iterator<Item = &Value>| -> Option<u128> { it.map(fee).sum::<Option<u128>>() };
    let contract: Vec<&Value> = steps.iter().filter(|s| s["scope"] == "contract").collect();
    let decl: Vec<&Value> = contract.iter().copied().filter(|s| s["step"] == "declare").collect();
    row.declared = decl.iter().filter(|s| s["status"] == "already declared").count();
    row.declare_new = decl.len() - row.declared;
    row.declare_fee = sum(&mut decl.iter().copied());
    row.deploy_fee = sum(&mut contract.iter().copied().filter(|s| s["step"] != "declare"));
    row.network_fee = sum(&mut steps.iter().filter(|s| s["scope"] == "network"));
    let failed: Vec<String> = steps.iter().filter(|s| fee(s).is_none()).map(|s| format!("{} {}: {}", s["step"].as_str().unwrap_or(""), s["label"].as_str().unwrap_or(""), s["status"].as_str().unwrap_or(""))).collect();
    row.note = failed.join("; ").chars().take(120).collect();
    // A constructor that calls a contract not deployed yet reverts in
    // the estimate: say which, since deploying it first fixes that.
    let missing: Vec<&str> = refs.iter().filter(|(_, a)| a.as_str() == NOT_DEPLOYED).map(|(s, _)| s.as_str()).collect();
    if !failed.is_empty() && !missing.is_empty() {
        row.note = format!("deploy estimated after {} is deployed (its constructor calls it); {}", missing.join(", "), row.note);
    }
}

fn registry(reg: &Path, network: &str, acct: &Acct) -> Result<bool> {
    let mut a = vec!["attestations".into(), "deploy".into(), "--network".into(), network.into(), "--json".into()];
    a.extend(acct.args());
    let (ok, v) = hyperdrive_json(&a)?;
    let addr = v["address"].as_str().filter(|_| ok).context("hyperdrive attestations deploy failed")?;
    let mut st = NetworkState::load(reg, network)?;
    st.attestations = Some(addr.to_string());
    st.save(reg)?;
    println!("attestation registry on {network}: {addr} (class {}, owner {})", v["class_hash"].as_str().unwrap_or("?"), v["owner"].as_str().unwrap_or("?"));
    Ok(true)
}

// ---------------------------------------------------------------- attest

fn attest(reg: &Path, e: &Entry, network: &str, acct: &Acct) -> Result<bool> {
    eprintln!("\n== attest {} on {network}", e.slug);
    let mut st = NetworkState::load(reg, network)?;
    let Some(att) = st.attestations.clone() else { bail!("no attestation registry for {network} in the state; run `hdreg registry --network {network} --account ...`") };
    let Some(d) = st.contracts.get(&e.slug).cloned() else {
        println!("{:<28} skipped: not deployed on {network}", e.slug);
        return Ok(false);
    };
    let mut a = verify_args(reg, e, true)?;
    a.extend(["--starknet".into(), d.address.clone(), "--network".into(), network.into(), "--attest".into(), "--registry".into(), att]);
    a.extend(acct.args());
    let (ok, v) = hyperdrive_json(&a)?;
    let Some(at) = v.get("attestation").filter(|x| !x.is_null() && ok) else {
        println!("{:<28} NOT ATTESTED: {}", e.slug, v["message"].as_str().unwrap_or("hyperdrive verify failed (see above)"));
        return Ok(false);
    };
    let id = at["id"].as_u64().context("attestation id")?;
    let rec = Attested {
        id,
        attester: at["attester"].as_str().unwrap_or_default().into(),
        tx: at["tx"].as_str().map(String::from),
        time: at["time"].as_u64().map(rfc3339).unwrap_or_else(now),
        kind: "rebuild".into(),
        class_hash: v.pointer("/build/classes/0/class_hash").and_then(Value::as_str).unwrap_or_default().into(),
        config_hash: v.pointer("/inputs/felt").and_then(Value::as_str).unwrap_or_default().into(),
        hyperdrive_commit: v.pointer("/hyperdrive/commit").and_then(Value::as_str).unwrap_or_default().into(),
    };
    let entry = st.contracts.get_mut(&e.slug).unwrap();
    let existing = entry.attestations.iter().any(|x| x.id == id);
    if !existing {
        entry.attestations.push(rec);
    }
    st.save(reg)?;
    println!("{:<28} attestation #{id}{}", e.slug, if at["existing"] == true { " (already on-chain)" } else { "" });
    Ok(true)
}

fn attestation_id(reg: &Path, slug: &str, network: &str, id: Option<u64>) -> Result<u64> {
    if let Some(i) = id {
        return Ok(i);
    }
    let st = NetworkState::load(reg, network)?;
    st.contracts.get(slug).and_then(|d| d.attestations.last()).map(|a| a.id).with_context(|| format!("`{slug}` has no attestation recorded on {network}"))
}

// ---------------------------------------------------------------- site, status, publish

fn write_site(reg: &Path, c: &Catalog, network: &str, out: &Path, sample: bool) -> Result<()> {
    let st = NetworkState::load(reg, network)?;
    // The hyperdrive that built the results, if they agree; else this one.
    let mut hd: Vec<Value> = c.contracts.iter().filter_map(|e| SyncResult::load(reg, &e.slug)).map(|r| r.verify["hyperdrive"].clone()).filter(|v| !v.is_null()).collect();
    hd.dedup();
    let hyperdrive = if hd.len() == 1 { hd.remove(0) } else { hyperdrive_version() };
    // Contracts hyperdrive does not launch (other projects' tokens) stay
    // in the catalog and its builds, not on the site.
    let shown: Vec<Entry> = c.contracts.iter().filter(|e| e.not_launched.is_empty()).cloned().collect();
    let n = site::write(out, &shown, &c.protocols, reg, &st, &now(), hyperdrive, sample)?;
    println!("wrote {n} contracts to {}", out.display());
    Ok(())
}

fn status(reg: &Path, c: &Catalog, network: &str) -> Result<bool> {
    let st = NetworkState::load(reg, network)?;
    println!("{:<30} {:<10} {:<9} {:<26} {:<10} {:<14} {:<8} attention", "contract", "sourcify", "check", "build", "scenario", format!("deploy ({network})"), "attest");
    for e in &c.contracts {
        let r = SyncResult::load(reg, &e.slug);
        let d = st.contracts.get(&e.slug);
        let v = r.as_ref().map(|r| &r.verify);
        let sourcify = v.and_then(|v| v.pointer("/ethereum/match")).and_then(Value::as_str).unwrap_or("-");
        let check = match v.and_then(|v| v.pointer("/check/clean")).and_then(Value::as_bool) {
            Some(true) => "clean",
            Some(false) => "blocked",
            None => "-",
        };
        let build = match &r {
            Some(r) if r.built() => {
                let cs = r.verify.pointer("/build/classes").and_then(Value::as_array).map(Vec::len).unwrap_or(0);
                let max = r.verify.pointer("/build/classes").and_then(Value::as_array).into_iter().flatten().filter_map(|c| c["casm_felts"].as_u64()).max().unwrap_or(0);
                format!("{cs} class(es), max {max}{}", if r.fits() { "" } else { " OVER" })
            }
            Some(_) => "failed".into(),
            None => "not synced".into(),
        };
        let scenario = match r.as_ref().and_then(SyncResult::tests_pass) {
            Some(true) => "pass",
            Some(false) => "MISMATCH",
            None => "-",
        };
        let current = d.is_some_and(|d| r.as_ref().and_then(SyncResult::main_class) == Some(d.class_hash.as_str()));
        let deploy = match d {
            Some(d) if current => short(&d.address),
            Some(_) => "stale class".into(),
            None => "-".into(),
        };
        let attest = d.filter(|_| current).map(|d| d.attestations.len()).filter(|n| *n > 0).map(|n| format!("{n}")).unwrap_or("-".into());
        let attention = match &r {
            None => "run hdreg sync".to_string(),
            Some(r) => match r.failure() {
                Some(f) => f.lines().next().unwrap_or_default().chars().take(70).collect(),
                None if r.tests_pass() == Some(false) => "scenario does not match the EVM".into(),
                None if d.is_some() && !current => "deployed class is not this build: hdreg deploy".into(),
                None if d.is_none() && !e.undeployable.is_empty() => format!("not deployable on its own: {}", e.undeployable).chars().take(70).collect(),
                None if d.is_none() && !e.not_launched.is_empty() => format!("not launched: {}", e.not_launched).chars().take(70).collect(),
                None if d.is_none() => "ready to deploy".into(),
                None if attest == "-" => "deployed, not attested: hdreg attest".into(),
                None if !reg.join("scenarios").join(format!("{}.scenario", e.slug)).exists() => "no scenario (no gas, no diff test)".into(),
                None => String::new(),
            },
        };
        println!("{:<30} {:<10} {:<9} {:<26} {:<10} {:<14} {:<8} {attention}", e.slug, sourcify, check, build, scenario, deploy, attest);
    }
    for l in &c.locals {
        let d = st.contracts.get(&l.slug);
        let (deploy, attention) = match d {
            Some(d) => (short(&d.address), if d.wired.len() < l.after.len() { "wiring not finished: hdreg deploy" } else { "" }),
            None => ("-".into(), "local source: hdreg deploy"),
        };
        println!("{:<30} {:<10} {:<9} {:<26} {:<10} {:<14} {:<8} {attention}", l.slug, "local", "-", l.source, "-", deploy, "-");
    }
    Ok(true)
}

fn short(a: &str) -> String {
    if a.len() > 12 { format!("{}..{}", &a[..6], &a[a.len() - 4..]) } else { a.to_string() }
}

fn publish(reg: &Path, c: &Catalog, network: &str, remote: &str, dry: bool) -> Result<bool> {
    let site_dir = reg.join("site");
    let data = site_dir.join("data");
    let dist = site_dir.join("dist");
    let build_py = site_dir.join("build.py");
    if !build_py.exists() {
        bail!("{} not found: the site generator lives there", build_py.display());
    }
    let steps: Vec<(String, Vec<String>)> = vec![
        ("uv".into(), vec!["run".into(), build_py.display().to_string(), "--data".into(), data.display().to_string(), "--out".into(), dist.display().to_string()]),
        ("rsync".into(), vec!["-az".into(), "--delete".into(), format!("{}/", dist.display()), format!("{}/", remote.trim_end_matches('/'))]),
    ];
    if dry {
        println!("hdreg site --network {network} --out {}", data.display());
    } else {
        write_site(reg, c, network, &data, false)?;
    }
    for (cmd, args) in &steps {
        println!("$ {cmd} {}", args.join(" "));
        if !dry {
            let s = Command::new(cmd).args(args).status().with_context(|| format!("running {cmd}"))?;
            if !s.success() {
                bail!("{cmd} failed");
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    #[test]
    fn cli_is_consistent() {
        use clap::CommandFactory;
        super::Cli::command().debug_assert();
    }

    #[test]
    fn rfc3339_dates() {
        assert_eq!(super::rfc3339(0), "1970-01-01T00:00:00Z");
        assert_eq!(super::rfc3339(1_700_000_000), "2023-11-14T22:13:20Z");
        assert_eq!(super::rfc3339(1_709_210_096), "2024-02-29T12:34:56Z");
    }

    #[test]
    fn account_args_never_carry_keys() {
        let a = super::Acct { account: Some("me".into()), accounts_file: None, keystore: None, address: None };
        assert_eq!(a.args(), vec!["--account", "me"]);
    }
}
