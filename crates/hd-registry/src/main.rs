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

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use hd_registry::catalog::{self, Catalog, Entry};
use hd_registry::site::{self, SyncResult};
use hd_registry::sourcify;
use hd_registry::state::{Attested, Deployed, NetworkState};
use serde_json::{Value, json};

#[derive(Parser)]
#[command(name = "hdreg", version, about = "Manage hyperdrive's contract registry: catalog, builds, deployments, attestations, site")]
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
    /// Add an Ethereum contract to the catalog, prefilled from Sourcify.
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
    /// Fetch, check and build (hyperdrive verify), run the scenario if any; write registry/out/<slug>/result.json.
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
    /// Deploy built contracts with `hyperdrive deploy`; skips what the network already runs.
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
    /// Deploy the attestation registry (HdAttestations) on a network, once; the account owns it.
    Registry {
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Attest deployed contracts (hyperdrive verify --attest): rebuild, compare, record on-chain.
    Attest {
        #[command(flatten)]
        which: Which,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Owner: feature (or --off unfeature) a contract's latest attestation on-chain.
    Feature {
        slug: String,
        #[arg(long)]
        off: bool,
        #[arg(long, default_value = "sepolia")]
        network: String,
        #[command(flatten)]
        acct: Acct,
    },
    /// Owner: flag a contract's attestation revoked (latest, or --id), with a reason.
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
    /// Write the explorer's data (index.json, contracts/<slug>.json) per registry/SCHEMA.md.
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
    /// One table: every contract's build, verify, deploy and attest status, and what needs attention.
    Status {
        #[arg(long, default_value = "sepolia")]
        network: String,
    },
    /// Write the site data, build the site (registry/site/build.py) and rsync dist/ to the web server.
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
            let mut ok = true;
            for e in c.select(which.slug.as_deref(), which.all)? {
                ok &= deploy(&reg, e, &network, &acct, dry_run)?;
            }
            Ok(ok)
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
        solc: None,
        headline: None,
        acknowledge: Default::default(),
        config: String::new(),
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

fn deploy(reg: &Path, e: &Entry, network: &str, acct: &Acct, dry_run: bool) -> Result<bool> {
    eprintln!("\n== deploy {} to {network}", e.slug);
    let Some(r) = SyncResult::load(reg, &e.slug) else { bail!("{}: run `hdreg sync {}` first", e.slug, e.slug) };
    if let Some(f) = r.failure() {
        println!("{:<28} skipped: {f}", e.slug);
        return Ok(false);
    }
    let main = r.main_class().context("no main class in the result")?.to_string();
    let mut st = NetworkState::load(reg, network)?;
    if let Some(d) = st.contracts.get(&e.slug)
        && d.class_hash == main
    {
        let v = on_chain_match(reg, e, &d.address, network)?;
        if v.pointer("/starknet/match") == Some(&Value::Bool(true)) {
            println!("{:<28} already deployed at {} (class {main}, verdict {})", e.slug, d.address, v["verdict"].as_str().unwrap_or("?"));
            return Ok(true);
        }
        eprintln!("  recorded deployment {} does not run this build ({}); deploying again", d.address, v["message"].as_str().unwrap_or(""));
    }
    let target = r.verify.pointer("/ethereum/compilation_target").and_then(Value::as_str).unwrap_or_default();
    let (path, name) = target.rsplit_once(':').context("no compilation target")?;
    let work = std::path::absolute(work_dir(reg, &e.slug))?;
    let sol = work.join(sourcify::source_path(path)?);
    let solc = r.verify.pointer("/build/solc").and_then(Value::as_str).unwrap_or_default().to_string();
    let mut a = vec!["--solc".into(), solc, "deploy".into(), sol.display().to_string(), "-c".into(), name.into(), "--network".into(), network.into()];
    if !e.args.is_empty() {
        a.extend(["--args".into(), e.args.clone()]);
    }
    a.extend(acct.args());
    if dry_run {
        a.push("--dry-run".into());
        return Ok(hyperdrive(&a)?.status.success());
    }
    if !hyperdrive(&a)?.status.success() {
        println!("{:<28} DEPLOY FAILED (see above)", e.slug);
        return Ok(false);
    }
    // hyperdrive deploy records out/<Name>/deployments.json, keyed by network.
    let rec_path = work.join("out").join(name).join("deployments.json");
    let rec: Value = serde_json::from_str(&std::fs::read_to_string(&rec_path).with_context(|| format!("reading {}", rec_path.display()))?)?;
    let rec = rec.get(network).with_context(|| format!("no `{network}` deployment in {}", rec_path.display()))?;
    let s = |k: &str| rec.get(k).and_then(Value::as_str).map(String::from);
    let d = Deployed {
        address: s("address").context("deployment has no address")?,
        evm_address: s("evm_address"),
        class_hash: s("class_hash").unwrap_or_default(),
        deploy_tx: s("tx"),
        deploy_block: rec.get("block").and_then(Value::as_u64),
        registry: s("registry"),
        deployed_at: Some(now()),
        attestations: Vec::new(),
    };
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
    Ok(matched)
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
    let n = site::write(out, &c.contracts, reg, &st, &now(), hyperdrive, sample)?;
    println!("wrote {n} contracts to {}", out.display());
    Ok(())
}

fn status(reg: &Path, c: &Catalog, network: &str) -> Result<bool> {
    let st = NetworkState::load(reg, network)?;
    println!("{:<26} {:<10} {:<9} {:<26} {:<10} {:<14} {:<8} attention", "contract", "sourcify", "check", "build", "scenario", format!("deploy ({network})"), "attest");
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
                None if d.is_none() => "ready to deploy".into(),
                None if attest == "-" => "deployed, not attested: hdreg attest".into(),
                None if !reg.join("scenarios").join(format!("{}.scenario", e.slug)).exists() => "no scenario (no gas, no diff test)".into(),
                None => String::new(),
            },
        };
        println!("{:<26} {:<10} {:<9} {:<26} {:<10} {:<14} {:<8} {attention}", e.slug, sourcify, check, build, scenario, deploy, attest);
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
