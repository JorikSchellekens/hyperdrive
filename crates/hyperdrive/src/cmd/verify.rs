//! `hyperdrive verify <eth address>`: rebuild a Sourcify-verified Ethereum
//! contract and compare the classes with a Starknet deployment.
//!
//! 1. Fetch the verified sources and compiler input from Sourcify and lay
//!    them out as a project (crates/hd-registry `sourcify`).
//! 2. `check` and `build` with the contract's exact solc version.
//! 3. With `--starknet`, read the deployed class hash and compare it with
//!    the built main class (which embeds the part class hashes), and check
//!    that the part classes are declared.
//! 4. With `--attest`, record the result in the network's HdAttestations.
//!
//! The build input hash (hd-registry `inputs`) names everything the classes
//! depend on besides hyperdrive itself; the hyperdrive version and commit
//! are reported next to it.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result, anyhow, bail};
use hd_registry::attest::{self, Claim, Kind};
use hd_registry::inputs::Inputs;
use hd_registry::sourcify::{self, Verified};
use serde_json::{Value, json};
use starknet_rust::accounts::Account;
use starknet_rust::core::types::{Call, Felt};
use starknet_rust::core::utils::get_selector_from_name;

use crate::cmd::deploy::{self, hexf};
use crate::net::{self, AccountSpec, Net, State};
use crate::project::Options;
use crate::ui;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
pub const COMMIT: &str = env!("HD_COMMIT");

/// How full a class may be for Starknet to declare it (hd_cairo::declare_limits).
fn budget() -> hd_cairo::declare_limits::Budget {
    hd_cairo::declare_limits::Budget::default()
}

pub struct VerifyArgs<'a> {
    pub address: &'a str,
    pub chain: u64,
    /// Project directory (default ~/.hyperdrive/verify/<chain>/<address>).
    pub dir: Option<&'a Path>,
    /// hyperdrive.toml to build with.
    pub config: Option<&'a Path>,
    /// Use the sources already laid out in the directory.
    pub offline: bool,
    pub starknet: Option<&'a str>,
    pub network: &'a str,
    pub json: bool,
    pub attest: Option<AccountSpec<'a>>,
    /// HdAttestations address (default: the one recorded for the network).
    pub registry: Option<&'a str>,
    /// Build with this solc instead of the deployed contract's (whose IR
    /// pipeline may be incomplete before 0.8.13). The result is a build,
    /// never a verification: the verdict is at best `built`.
    pub build_solc: Option<&'a str>,
}

pub fn default_dir(chain: u64, address: &str) -> Result<PathBuf> {
    Ok(hd_solc::home()?.join("verify").join(chain.to_string()).join(address.to_lowercase()))
}

pub fn run(a: VerifyArgs) -> Result<bool> {
    if a.json {
        ui::set_quiet(true);
    }
    let address = sourcify::checksum(a.address)?;
    let dir = match a.dir {
        Some(d) => d.to_path_buf(),
        None => default_dir(a.chain, &address)?,
    };
    std::fs::create_dir_all(&dir)?;
    let dir = dir.canonicalize()?;

    // 1. Sources.
    let v: Verified = if a.offline {
        let v = sourcify::read_layout(&dir).context("--offline needs a directory an earlier `verify` laid out")?;
        if !v.address.eq_ignore_ascii_case(&address) || v.chain_id != a.chain {
            bail!("{} holds {} on chain {}, not {address} on chain {}", dir.display(), v.address, v.chain_id, a.chain);
        }
        v
    } else {
        ui::step("Fetching", &format!("{address} (chain {}) from Sourcify", a.chain));
        sourcify::fetch(a.chain, &address)?
    };
    let config = match a.config {
        Some(p) => std::fs::read_to_string(p).with_context(|| format!("reading {}", p.display()))?,
        None if a.offline => std::fs::read_to_string(dir.join("hyperdrive.toml")).unwrap_or_default(),
        None => String::new(),
    };
    let layout = sourcify::layout(&v, &dir, &config)?;
    let solc = a.build_solc.unwrap_or(&v.solc).to_string();
    // A build with another solc (never a verification): sources pinned to
    // the deployed version (`pragma solidity 0.8.9;`) would refuse it, so
    // exact pins become `^` pins in the laid-out copy.
    let relaxed = if solc != v.solc { relax_pragmas(&v, &dir)? } else { Vec::new() };
    let inputs = Inputs::new(&config, &solc, v.evm_version(), &v.remappings, &v.compilation_target(), v.source_hashes());
    ui::row("sourcify", &format!("{:?}", v.matched).to_lowercase(), &format!("{} with solc {}, {} sources", v.compilation_target(), v.solc, v.sources.len()));
    ui::row("project", "", &ui::tilde(&dir));

    let mut report = json!({
        "hyperdrive": { "version": VERSION, "commit": COMMIT },
        "ethereum": {
            "chain_id": v.chain_id,
            "address": v.address,
            "match": v.matched,
            "creation_match": v.creation_match,
            "runtime_match": v.runtime_match,
            "verified_at": v.verified_at,
            "code_hash": v.code_hash,
            "solc": v.solc,
            "optimizer_runs": v.optimizer_runs(),
            "via_ir": v.via_ir(),
            "evm_version": v.evm_version(),
            "compilation_target": v.compilation_target(),
            "source_url": sourcify::source_url(v.chain_id, &v.address),
            "libraries": v.libraries(),
            "is_proxy": v.is_proxy,
            "implementations": v.implementations,
            "deployer": v.deployer,
            "creation_tx": v.creation_tx,
        },
        "project": dir.display().to_string(),
        "inputs": {
            "hash": inputs.hex(),
            "felt": format!("{:#x}", inputs.felt()),
            "hyperdrive_toml": inputs.hyperdrive_toml,
            "solc": inputs.solc,
            "solc_settings": inputs.solc_settings,
            "remappings": inputs.remappings,
        },
        "check": Value::Null,
        "build": { "ok": false, "error": Value::Null, "solc": solc, "pragmas_relaxed": relaxed },
        "starknet": Value::Null,
        "attestation": Value::Null,
    });

    // 2. Check and build.
    let file = layout.root.join(&layout.file);
    if solc != v.solc {
        ui::row("solc", &solc, &format!("instead of the deployed {}: a build, not a verification", v.solc));
    }
    let opts = Options { solc: &solc, contract: Some(&layout.contract), unoptimized: false };
    let built = check_and_build(&file, &opts, &mut report);
    let classes: Vec<(String, Felt)> = report["build"]["classes"]
        .as_array()
        .map(|cs| cs.iter().filter_map(|c| Some((c["name"].as_str()?.to_string(), Felt::from_hex(c["class_hash"].as_str()?).ok()?))).collect())
        .unwrap_or_default();

    // 3. The deployment.
    let mut verdict = if built { "built" } else { "failed" };
    let same_solc = solc == v.solc;
    let mut message = if built {
        format!("a correct deployment of {address} has main class {}", classes.first().map(|c| hexf(c.1)).unwrap_or_default())
    } else {
        format!("does not build: {}", report["build"]["error"].as_str().unwrap_or("check failed"))
    };
    let rt = deploy::runtime()?;
    if let (Some(sn), true) = (a.starknet, built) {
        let sn = Felt::from_hex(sn).map_err(|_| anyhow!("--starknet takes a Starknet address"))?;
        let st = rt.block_on(compare(sn, a.network, &classes, report["build"]["typed"].as_bool().unwrap_or(false), &report))?;
        let ok = same_solc && st["match"].as_bool() == Some(true) && st["parts_declared"].as_bool() != Some(false);
        (verdict, message) = match (st["class_hash"].is_null(), ok) {
            (true, _) => ("not-deployed", format!("no contract at {} on {}", hexf(sn), a.network)),
            (false, true) => ("match", format!("{} on {} runs exactly the classes built from {address}'s verified sources", hexf(sn), a.network)),
            (false, false) if !same_solc && st["match"] == true => (
                "built",
                format!("{} on {} runs this build, made with solc {solc} instead of the deployed {}: not a verification", hexf(sn), a.network, v.solc),
            ),
            (false, false) if st["match"] == true => ("mismatch", format!("{} on {} has the main class, but a part class is not declared", hexf(sn), a.network)),
            (false, false) => (
                "mismatch",
                format!("{} on {} has class {}, the build has {}", hexf(sn), a.network, st["class_hash"].as_str().unwrap_or("?"), classes.first().map(|c| hexf(c.1)).unwrap_or_default()),
            ),
        };
        report["starknet"] = st;
    }
    report["verdict"] = json!(verdict);
    report["message"] = json!(message);

    // 4. Attest.
    if let Some(spec) = &a.attest {
        // Only a build from the deployed solc is a claim about the Ethereum
        // contract (a --build-solc build never is).
        if !same_solc {
            bail!("not attesting: built with solc {solc}, the Ethereum contract was compiled with {}", v.solc);
        }
        if !(verdict == "match" || (verdict == "built" && a.starknet.is_none())) {
            bail!("not attesting: {message}");
        }
        let claim = Claim {
            chain_id: v.chain_id,
            eth_address: alloy_primitives::Address::parse_checksummed(&v.address, None).map(|x| x.0.0).unwrap_or_default(),
            code_hash: alloy_primitives::B256::from_slice(&hex_bytes(&v.code_hash)?).0,
            starknet_address: a.starknet.map(Felt::from_hex).transpose()?.unwrap_or(Felt::ZERO),
            main_class: classes[0].1,
            classes_hash: attest::classes_hash(&classes.iter().map(|c| c.1).collect::<Vec<_>>()),
            hyperdrive_version: VERSION.into(),
            hyperdrive_commit: attest::commit_string(COMMIT),
            config_hash: inputs.felt(),
            kind: Kind::Rebuild,
        };
        report["attestation"] = rt.block_on(attest_claim(&claim, a.network, spec, a.registry))?;
    }

    if a.json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        human(&report);
    }
    Ok(matches!(verdict, "match" | "built"))
}

/// In the laid-out sources, turn exact version pins (`pragma solidity
/// 0.8.9;` or `=0.8.9`) into `^0.8.9`, so a newer 0.8 solc accepts them.
/// Returns the files changed. Only for `--build-solc` builds.
fn relax_pragmas(v: &Verified, dir: &Path) -> Result<Vec<String>> {
    let mut changed = Vec::new();
    for name in v.sources.keys() {
        let p = dir.join(sourcify::source_path(name)?);
        let text = std::fs::read_to_string(&p)?;
        let out = relax_pragma_text(&text);
        if out != text {
            std::fs::write(&p, out)?;
            changed.push(name.clone());
        }
    }
    Ok(changed)
}

fn relax_pragma_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let t = line.trim_start();
        let pin = t.strip_prefix("pragma solidity").and_then(|r| r.trim().strip_suffix(';').map(str::trim)).map(|r| r.trim_start_matches('=').trim());
        match pin {
            Some(ver) if !ver.is_empty() && ver.chars().all(|c| c.is_ascii_digit() || c == '.') => {
                let indent = &line[..line.len() - t.len()];
                let nl = if line.ends_with('\n') { "\n" } else { "" };
                out.push_str(&format!("{indent}pragma solidity ^{ver};{nl}"));
            }
            _ => out.push_str(line),
        }
    }
    out
}

fn hex_bytes(s: &str) -> Result<Vec<u8>> {
    Ok(alloy_primitives::hex::decode(s.trim_start_matches("0x"))?)
}

/// Check and build into `report["check"]` and `report["build"]`; true when built.
fn check_and_build(file: &Path, opts: &Options, report: &mut Value) -> bool {
    let unit = match crate::project::load(file, opts) {
        Ok(u) => u,
        Err(e) => {
            report["build"]["error"] = json!(format!("{e:#}"));
            return false;
        }
    };
    let rep = hd_check::check(&unit.yul, &unit.config);
    report["check"] = check_json(&unit, &rep);
    report["build"]["typed"] = json!(unit.config.abi.typed);
    // solc could not generate EVM code (stack too deep): the classes come
    // from its complete Yul, but no scenario can run against revm.
    report["build"]["evm_code_skipped"] = json!(unit.evm_code_skipped);
    // The address mode (hyperdrive.toml `[addresses]`): how the contract maps
    // Starknet addresses to 160-bit ones; explorers need it to show them.
    report["build"]["addresses"] = json!({
        "ethereum_accounts": unit.config.addresses.ethereum_accounts,
        "contract_aliases": unit.config.addresses.contract_aliases,
        "mode": unit.config.addresses.mode(),
    });
    // The solc JSON ABI: what the explorer's read/write tabs call.
    report["abi"] = unit.contract.abi.clone();
    if !rep.is_clean() {
        report["build"]["error"] = json!("the environment check has blocking findings");
        return false;
    }
    let t = Instant::now();
    let b = match crate::cmd::build::build(file, opts) {
        Ok(b) => b,
        Err(e) => {
            report["build"]["error"] = json!(format!("{e:#}"));
            return false;
        }
    };
    report["build"]["seconds"] = json!((t.elapsed().as_secs_f64() * 10.0).round() / 10.0);
    match classes_json(&b) {
        Ok((classes, infra)) => {
            let fits = classes.iter().all(|c| c["over_limits"].as_str() == Some(""));
            let hashes: Vec<Felt> = classes.iter().filter_map(|c| Felt::from_hex(c["class_hash"].as_str()?).ok()).collect();
            report["build"]["ok"] = json!(true);
            report["build"]["fits"] = json!(fits);
            report["build"]["classes"] = json!(classes);
            report["build"]["classes_hash"] = json!(hexf(attest::classes_hash(&hashes)));
            report["build"]["infrastructure"] = json!(infra);
            report["build"]["assumptions"] = json!(assumptions(&std::fs::read_to_string(b.out_dir.join("ASSUMPTIONS.md")).unwrap_or_default()));
            report["build"]["out"] = json!(b.out_dir.display().to_string());
            // Solidity signature -> typed Starknet entry point (hd-lower typed.rs);
            // functions without one are called through `__evm_call`.
            report["build"]["entry_points"] =
                json!(b.lowered.entries.iter().map(|(name, sig)| json!({ "signature": sig, "entry_point": name })).collect::<Vec<_>>());
            report["build"]["untyped"] = json!(b.lowered.skipped.iter().map(|(sig, why)| json!({ "signature": sig, "reason": why })).collect::<Vec<_>>());
            fits
        }
        Err(e) => {
            report["build"]["error"] = json!(format!("{e:#}"));
            false
        }
    }
}

/// `- A-ALIAS: text` lines of ASSUMPTIONS.md as `{ id, text }`.
fn assumptions(md: &str) -> Vec<Value> {
    md.lines()
        .filter_map(|l| l.strip_prefix("- "))
        .filter_map(|l| l.split_once(": "))
        .map(|(id, text)| json!({ "id": id.split(' ').next().unwrap_or(id), "text": text }))
        .collect()
}

/// Findings as in registry/SCHEMA.md (file, line, column, snippet), and tier counts.
fn check_json(unit: &crate::project::Unit, rep: &hd_check::Report) -> Value {
    use hd_check::Tier;
    let findings: Vec<Value> = rep
        .findings
        .iter()
        .map(|f| {
            let (file, line, col, snippet) = match f.src().and_then(|s| unit.sources.get(&s.source).map(|(n, t)| (s, n, t))) {
                Some((s, name, text)) => {
                    let (line, col) = crate::cmd::check::line_col(text, s.start as usize);
                    let snippet = text.lines().nth(line - 1).unwrap_or_default().trim().chars().take(160).collect::<String>();
                    (json!(name), json!(line), json!(col), json!(snippet))
                }
                None => (Value::Null, Value::Null, Value::Null, Value::Null),
            };
            json!({
                "code": f.code.code, "tier": f.code.tier, "title": f.code.title, "file": file, "line": line, "column": col,
                "snippet": snippet, "acknowledged": f.acknowledged, "detail": f.detail,
            })
        })
        .collect();
    json!({
        "clean": rep.is_clean(),
        "exact_ops": rep.exact_ops,
        "tiers": {
            "exact": rep.exact_ops + rep.count(Tier::Exact),
            "mapped": rep.count(Tier::Mapped),
            "divergent": rep.count(Tier::Divergent),
            "blocked": rep.count(Tier::Blocked),
            "info": rep.count(Tier::Info),
        },
        "findings": findings,
    })
}

/// The built classes (main first, then the constructor and part classes)
/// and the network infrastructure classes they rely on.
fn classes_json(b: &crate::pipeline::Built) -> Result<(Vec<Value>, Vec<Value>)> {
    let name = &b.unit.contract.name;
    let ident = name.replace('$', "_S");
    let mut names = vec![(name.clone(), "main")];
    if let Some(plan) = std::fs::read_to_string(crate::pipeline::split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t))
        && plan.is_split()
    {
        for n in plan.class_names(&ident) {
            let kind = if n.ends_with("_Ctor") { "constructor" } else if n[ident.len()..].starts_with("_O") { "outline" } else { "part" };
            names.push((n, kind));
        }
    }
    let one = |n: &str| -> Result<Value> {
        let sierra = b.out_dir.join(format!("{n}.contract_class.json"));
        let casm_text = std::fs::read_to_string(b.out_dir.join(format!("{n}.compiled_contract_class.json")))?;
        let casm: Value = serde_json::from_str(&casm_text)?;
        let declare = hd_cairo::declare_limits::measure_class(&std::fs::read_to_string(&sierra)?, &casm_text, None)?;
        let (blake, _) = hd_cairo::class_hash::compiled_class_hashes(&casm_text)?;
        Ok(json!({
            "name": n,
            "class_hash": hexf(deploy::class_hash_of(&sierra)?),
            "compiled_class_hash": hexf(blake),
            "casm_felts": casm["bytecode"].as_array().map(Vec::len),
            "declare": declare,
            "over_limits": declare.describe_over(&budget()),
        }))
    };
    let mut classes = Vec::new();
    for (n, role) in &names {
        let mut c = one(n)?;
        c["role"] = json!(role);
        classes.push(c);
    }
    // Linked libraries: their own classes, declared and run by library call.
    for l in &b.libraries {
        for (i, lc) in l.classes.iter().enumerate() {
            let mut c = one(&lc.name)?;
            c["role"] = json!(if i == 0 { "library" } else { "library part" });
            c["library"] = json!(l.fq);
            if i == 0 {
                c["alias"] = json!(format!("0x{}", alloy_primitives::hex::encode(l.alias)));
            }
            classes.push(c);
        }
    }
    let mut infra = Vec::new();
    for n in std::iter::once("HdRegistry").chain(hd_lower::runtime::PRECOMPILE_CLASSES.iter().map(|(i, _, _)| *i)) {
        let sierra = b.out_dir.join(format!("{n}.contract_class.json"));
        if sierra.exists() {
            infra.push(json!({ "name": n, "class_hash": hexf(deploy::class_hash_of(&sierra)?) }));
        }
    }
    Ok((classes, infra))
}

/// Compare the deployment at `sn` with the build.
async fn compare(sn: Felt, network: &str, classes: &[(String, Felt)], typed: bool, report: &Value) -> Result<Value> {
    let state = State::load()?;
    let net = Net::resolve(network, &state)?;
    let client = net.client()?;
    let chain = net::call_chain_id(&client, &net).await?;
    let deployed = net::class_at(&client, sn).await?;
    let mut parts = Vec::new();
    for (n, h) in classes.iter().skip(1) {
        parts.push(json!({ "name": n, "class_hash": hexf(*h), "declared": net::declared(&client, *h).await? }));
    }
    // HdAbi: typed entry points with dynamic signatures library-call it.
    let mut infra = Vec::new();
    if typed {
        if let Some(h) = report["build"]["infrastructure"].as_array().into_iter().flatten().find(|c| c["name"] == "HdAbi").and_then(|c| c["class_hash"].as_str()) {
            let h = Felt::from_hex(h)?;
            infra.push(json!({ "name": "HdAbi", "class_hash": hexf(h), "declared": net::declared(&client, h).await? }));
        }
    }
    let alias = match deployed {
        Some(_) => net::call(&client, sn, "__hd_alias", vec![]).await.ok().and_then(|r| {
            let lo: u128 = r.first()?.to_biguint().try_into().ok()?;
            let hi: u128 = r.get(1)?.to_biguint().try_into().ok()?;
            let w: alloy_primitives::U256 = (alloy_primitives::U256::from(hi) << 128) | alloy_primitives::U256::from(lo);
            Some(alloy_primitives::Address::from_word(alloy_primitives::B256::from(w)).to_checksum(None))
        }),
        None => None,
    };
    let all_declared = parts.iter().chain(&infra).all(|p| p["declared"] == true);
    Ok(json!({
        "network": net.key,
        "chain_id": starknet_rust::core::utils::parse_cairo_short_string(&chain).unwrap_or_default(),
        "address": hexf(sn),
        "class_hash": deployed.map(hexf),
        "expected_class_hash": classes.first().map(|c| hexf(c.1)),
        "match": deployed.is_some() && deployed == classes.first().map(|c| c.1),
        "parts": parts,
        "infrastructure": infra,
        "parts_declared": all_declared,
        "evm_address": alias,
    }))
}

/// Send the claim to HdAttestations, unless this attester already made the same claim.
async fn attest_claim(claim: &Claim, network: &str, spec: &AccountSpec<'_>, registry: Option<&str>) -> Result<Value> {
    let state = State::load()?;
    let net = Net::resolve(network, &state)?;
    let reg = match registry {
        Some(r) => r.to_string(),
        None => state.networks.get(&net.key).and_then(|n| n.attestations.clone()).with_context(|| {
            format!("no attestation registry recorded for `{}`: pass --registry <address>, or deploy one with `hyperdrive attestations deploy --network {}`", net.key, net.key)
        })?,
    };
    let reg = Felt::from_hex(&reg)?;
    let client = net.client()?;
    let chain = net::call_chain_id(&client, &net).await?;
    let (acct, who) = net::account(spec, &net, &client, chain).await?;
    let me = acct.address();
    // The same claim from the same attester, not revoked: nothing to send.
    let ids = net::call(&client, reg, "by_ethereum", vec![Felt::from(claim.chain_id), Felt::from_bytes_be_slice(&claim.eth_address)])
        .await
        .map_err(|e| anyhow!("attestation registry by_ethereum: {e}"))?;
    for id in attest::ids(&ids)? {
        let r = net::call(&client, reg, "get", vec![Felt::from(id)]).await.map_err(|e| anyhow!("attestation registry get: {e}"))?;
        let a = attest::Attestation::from_felts(id, &r)?;
        if a.attester == me && a.claim == *claim && !a.revoked {
            ui::row("attest", "", &format!("already attested as #{id} by {who}"));
            return Ok(json!({ "registry": hexf(reg), "id": id, "attester": hexf(me), "tx": Value::Null, "time": a.timestamp, "existing": true }));
        }
    }
    let call = Call { to: reg, selector: get_selector_from_name("attest")?, calldata: claim.to_felts()? };
    let mut ledger = deploy::Ledger::default();
    ui::row("account", "", &who);
    let r = deploy::execute(&acct, &client, vec![call], "attest", &mut ledger).await?.context("attest sent nothing")?;
    let tx = r.receipt.transaction_hash();
    let sel = get_selector_from_name("Attested")?;
    let id = r
        .receipt
        .events()
        .iter()
        .find(|e| e.from_address == reg && e.keys.first() == Some(&sel))
        .and_then(|e| e.keys.get(1))
        .and_then(|k| u64::try_from(k.to_biguint()).ok())
        .context("no Attested event in the receipt")?;
    let a = net::call(&client, reg, "get", vec![Felt::from(id)]).await.map_err(|e| anyhow!("attestation registry get: {e}"))?;
    let a = attest::Attestation::from_felts(id, &a)?;
    ui::row("attested", &format!("#{id}"), &format!("in {} (tx {})", hexf(reg), hexf(*tx)));
    Ok(json!({ "registry": hexf(reg), "id": id, "attester": hexf(me), "tx": hexf(*tx), "time": a.timestamp, "existing": false }))
}

fn human(r: &Value) {
    ui::blank();
    let classes = r["build"]["classes"].as_array().cloned().unwrap_or_default();
    for c in &classes {
        let over = c["over_limits"].as_str().filter(|s| !s.is_empty()).map(|s| format!(", over: {s}")).unwrap_or_default();
        ui::row("class", c["name"].as_str().unwrap_or(""), &format!("{} ({} CASM felts{over})", c["class_hash"].as_str().unwrap_or(""), c["casm_felts"]));
    }
    for c in r["build"]["infrastructure"].as_array().into_iter().flatten() {
        ui::row("network", c["name"].as_str().unwrap_or(""), c["class_hash"].as_str().unwrap_or(""));
    }
    ui::row("inputs", "", &format!("{} (hyperdrive {} {})", r["inputs"]["hash"].as_str().unwrap_or(""), VERSION, COMMIT));
    if let Some(st) = r["starknet"].as_object() {
        ui::row("starknet", st["address"].as_str().unwrap_or(""), &format!("class {}", st["class_hash"].as_str().unwrap_or("none")));
        for p in st["parts"].as_array().into_iter().flatten().chain(st["infrastructure"].as_array().into_iter().flatten()) {
            ui::row("", p["name"].as_str().unwrap_or(""), if p["declared"] == true { "declared" } else { "NOT declared" });
        }
    }
    ui::blank();
    let verdict = r["verdict"].as_str().unwrap_or("");
    let msg = r["message"].as_str().unwrap_or("");
    match verdict {
        "match" | "built" => ui::ok(&format!("{verdict}: {msg}")),
        _ => ui::error(&format!("{verdict}: {msg}")),
    }
    if verdict == "built" {
        ui::hint("compare with a deployment: add --starknet <address> --network <name>");
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn relaxes_exact_pins_only() {
        let t = "// x\npragma solidity 0.8.9;\n  pragma solidity =0.8.4;\npragma solidity ^0.8.0;\npragma solidity >=0.8.0 <0.9.0;\n";
        assert_eq!(super::relax_pragma_text(t), "// x\npragma solidity ^0.8.9;\n  pragma solidity ^0.8.4;\npragma solidity ^0.8.0;\npragma solidity >=0.8.0 <0.9.0;\n");
    }

    #[test]
    fn parses_assumptions() {
        let md = "# T\n\n- A-ALIAS: contracts are registered.\n- HD0110 (mapped): value is an ERC20\n\nTrusted: solc.";
        let a = super::assumptions(md);
        assert_eq!(a.len(), 2);
        assert_eq!(a[0]["id"], "A-ALIAS");
        assert_eq!(a[1]["id"], "HD0110");
        assert_eq!(a[1]["text"], "value is an ERC20");
    }
}
