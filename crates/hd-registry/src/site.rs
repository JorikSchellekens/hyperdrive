//! The explorer's data (registry/SCHEMA.md): `index.json` and
//! `contracts/<slug>.json`, from the catalog, the per-contract results of
//! `hdreg sync` (registry/out/<slug>/result.json) and the network state.
//!
//! Every number comes from a measurement in the results; missing data is
//! `null`.

use std::path::Path;

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::catalog::Entry;
use crate::state::NetworkState;

/// What `hdreg sync` measured for one contract.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct SyncResult {
    /// RFC 3339.
    pub synced_at: String,
    /// `hyperdrive verify --json`, when it ran.
    #[serde(default)]
    pub verify: Value,
    /// Why verify could not run (Sourcify, solc, toolchain), if it could not.
    #[serde(default)]
    pub error: Option<String>,
    /// The scenario run, relative to the registry directory.
    #[serde(default)]
    pub scenario: Option<String>,
    /// `hyperdrive test <scenario> --json`.
    #[serde(default)]
    pub tests: Value,
    /// `hyperdrive bench <scenario> --json`.
    #[serde(default)]
    pub bench: Value,
}

pub fn result_path(registry: &Path, slug: &str) -> std::path::PathBuf {
    registry.join("out").join(slug).join("result.json")
}

impl SyncResult {
    pub fn load(registry: &Path, slug: &str) -> Option<SyncResult> {
        serde_json::from_str(&std::fs::read_to_string(result_path(registry, slug)).ok()?).ok()
    }
    pub fn save(&self, registry: &Path, slug: &str) -> Result<()> {
        let p = result_path(registry, slug);
        std::fs::create_dir_all(p.parent().unwrap())?;
        std::fs::write(&p, serde_json::to_string_pretty(self)? + "\n").with_context(|| format!("writing {}", p.display()))
    }

    pub fn built(&self) -> bool {
        self.verify.pointer("/build/ok").and_then(Value::as_bool).unwrap_or(false)
    }

    pub fn fits(&self) -> bool {
        self.built() && self.verify.pointer("/build/fits").and_then(Value::as_bool).unwrap_or(false)
    }

    pub fn main_class(&self) -> Option<&str> {
        self.verify.pointer("/build/classes/0/class_hash").and_then(Value::as_str)
    }

    /// Did every scenario run pass (returns, reverts, events and storage equal to revm)?
    pub fn tests_pass(&self) -> Option<bool> {
        let runs = self.tests.get("scenarios").or(self.tests.get("results")).and_then(Value::as_array)?;
        if runs.is_empty() {
            return None;
        }
        Some(runs.iter().all(|r| r.get("status").and_then(Value::as_str) == Some("pass")))
    }

    /// Why the contract cannot be deployed, if it cannot.
    pub fn failure(&self) -> Option<String> {
        if let Some(e) = &self.error {
            return Some(e.clone());
        }
        let v = &self.verify;
        if v.pointer("/check/clean").and_then(Value::as_bool) == Some(false) {
            let mut codes: Vec<String> = v
                .pointer("/check/findings")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter(|f| {
                    let t = f["tier"].as_str().unwrap_or_default();
                    t == "blocked" || (t == "divergent" && f["acknowledged"].is_null())
                })
                .filter_map(|f| f["code"].as_str().map(|c| format!("{c} {}", f["title"].as_str().unwrap_or_default())))
                .collect();
            codes.sort();
            codes.dedup();
            return Some(format!("check: {}", codes.join("; ")));
        }
        if !self.built() {
            return Some(v.pointer("/build/error").and_then(Value::as_str).unwrap_or("build did not run").to_string());
        }
        if !self.fits() {
            return Some("a class is over Starknet's class size limit".into());
        }
        None
    }
}

/// `deployed`, `verified`, `builds` or `failing` (SCHEMA.md).
pub fn status(r: Option<&SyncResult>, deployed: Option<&crate::state::Deployed>) -> &'static str {
    let Some(r) = r else { return "failing" };
    if r.failure().is_some() {
        return "failing";
    }
    // Verified needs the deployed contract's own solc (SCHEMA.md `build.solc`).
    let same_solc = r.verify.pointer("/build/solc") == r.verify.pointer("/ethereum/solc");
    let matched = same_solc && r.verify.pointer("/ethereum/match").and_then(Value::as_str).is_some();
    let on_chain = deployed.is_some_and(|d| Some(d.class_hash.as_str()) == r.main_class());
    match (matched, on_chain, deployed.is_some_and(|d| !d.attestations.is_empty())) {
        (true, true, true) => "deployed",
        (true, _, _) => "verified",
        _ => "builds",
    }
}

fn tiers(v: &Value) -> Value {
    let Some(c) = v.get("check").filter(|c| !c.is_null()) else { return Value::Null };
    c.get("tiers").cloned().unwrap_or(Value::Null)
}

/// Calls of the bench run: (call, evm_gas, l2_gas, typed l2_gas, ok).
fn bench_calls(r: &SyncResult) -> Vec<&Value> {
    r.bench.get("calls").and_then(Value::as_array).map(|a| a.iter().filter(|c| c["scenario"] != "native").collect()).unwrap_or_default()
}

fn gas_headline(e: &Entry, r: Option<&SyncResult>) -> Value {
    let Some(r) = r else { return Value::Null };
    let calls = bench_calls(r);
    let pick = match &e.headline {
        Some(h) => calls.iter().find(|c| c["call"].as_str() == Some(h.as_str())),
        None => calls.iter().find(|c| c["ok"] == true && !c["l2_gas"].is_null() && !c["call"].as_str().unwrap_or("").starts_with("deploy")),
    };
    match pick {
        Some(c) => json!({ "call": c["call"], "evm_gas": c["evm_gas"], "l2_gas": c["l2_gas"] }),
        None => Value::Null,
    }
}

fn starknet_address(d: Option<&crate::state::Deployed>, r: Option<&SyncResult>) -> Value {
    match (d, r.and_then(SyncResult::main_class)) {
        (Some(d), Some(c)) if d.class_hash == c => json!(d.address),
        _ => Value::Null,
    }
}

/// Solidity signature -> typed entry point name (from the build).
fn entry_points(v: &Value) -> Value {
    match v.pointer("/build/entry_points").and_then(Value::as_array) {
        Some(eps) => Value::Object(
            eps.iter().filter_map(|e| Some((e["signature"].as_str()?.to_string(), e["entry_point"].clone()))).collect(),
        ),
        None => Value::Null,
    }
}

/// Non-exact findings, identical ones (same code, file, title and
/// acknowledgement) merged with a `count`; `line`/`column` are the first.
fn merge_findings(all: &[Value]) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    for f in all.iter().filter(|f| f["tier"] != "exact") {
        let same = |g: &Value| g["code"] == f["code"] && g["file"] == f["file"] && g["title"] == f["title"] && g["acknowledged"] == f["acknowledged"];
        if let Some(g) = out.iter_mut().find(|g| same(g)) {
            g["count"] = json!(g["count"].as_u64().unwrap_or(1) + 1);
            continue;
        }
        out.push(json!({
            "code": f["code"], "tier": f["tier"], "title": f["title"], "file": f["file"], "line": f["line"], "column": f["column"],
            "snippet": f["snippet"], "acknowledged": f["acknowledged"], "count": 1,
        }));
    }
    out
}

/// `null` for an empty catalog text, else the text.
fn opt_text(t: &str) -> Value {
    if t.is_empty() { Value::Null } else { Value::from(t) }
}

/// One `index.json` summary.
pub fn summary(e: &Entry, r: Option<&SyncResult>, net: &NetworkState) -> Value {
    let d = net.contracts.get(&e.slug);
    let st = status(r, d);
    json!({
        "slug": e.slug,
        "name": e.name,
        "protocol": e.protocol,
        "kind": e.kind,
        "featured": e.featured,
        "status": st,
        "integration": opt_text(&e.integration),
        "failure": if st == "failing" { r.map(|r| r.failure()).unwrap_or(Some("not synced yet".into())).map(Value::from).unwrap_or(Value::Null) } else { Value::Null },
        "ethereum": { "chain_id": e.chain, "address": e.address },
        "starknet": { "address": starknet_address(d, r) },
        "tiers": r.map(|r| tiers(&r.verify)).unwrap_or(Value::Null),
        "fits": r.map(|r| r.fits()).unwrap_or(false),
        "gas_headline": gas_headline(e, r),
    })
}

/// One `contracts/<slug>.json`.
pub fn detail(e: &Entry, r: Option<&SyncResult>, net: &NetworkState) -> Value {
    let d = net.contracts.get(&e.slug);
    let st = status(r, d);
    let v = r.map(|r| &r.verify).unwrap_or(&Value::Null);
    let eth = v.get("ethereum").unwrap_or(&Value::Null);
    let on_chain = starknet_address(d, r);
    let classes: Vec<Value> = v
        .pointer("/build/classes")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .map(|c| json!({ "name": c["name"], "class_hash": c["class_hash"], "casm_felts": c["casm_felts"] }))
        .collect();
    let findings = merge_findings(v.pointer("/check/findings").and_then(Value::as_array).map(Vec::as_slice).unwrap_or_default());
    let calls = r.map(bench_calls).unwrap_or_default();
    let pass = r.and_then(SyncResult::tests_pass);
    let diff_runs: Vec<Value> =
        calls.iter().map(|c| json!({ "call": c["call"], "match": pass.map(Value::from).unwrap_or(Value::Null), "evm_gas": c["evm_gas"], "l2_gas": c["l2_gas"] })).collect();
    let summary_text = match (pass, calls.len()) {
        (Some(true), n) if n > 0 => json!(format!("{n} calls match the EVM on return data, reverts, events and storage")),
        (Some(false), _) => json!("the scenario does not match the EVM (see hdreg sync output)"),
        _ => Value::Null,
    };
    let gas: Vec<Value> =
        calls.iter().map(|c| json!({ "call": c["call"], "ok": c["ok"], "evm_gas": c["evm_gas"], "l2_gas": c["l2_gas"], "l2_gas_typed": c["typed_l2_gas"] })).collect();
    let attestations: Vec<Value> = d
        .filter(|_| !on_chain.is_null())
        .map(|d| d.attestations.iter().map(|a| json!({ "id": a.id, "attester": a.attester, "tx": a.tx, "time": a.time, "kind": a.kind })).collect())
        .unwrap_or_default();
    let mut reproduce = format!("hyperdrive verify {} --chain {}", e.address, e.chain);
    if !e.hyperdrive_toml().is_empty() {
        reproduce.push_str(&format!(" --config registry/configs/{}.toml", e.slug));
    }
    if let Some(a) = on_chain.as_str() {
        reproduce.push_str(&format!(" --starknet {a} --network {}", net.network));
    }
    json!({
        "slug": e.slug,
        "name": e.name,
        "protocol": e.protocol,
        "kind": e.kind,
        "description": e.description,
        "featured": e.featured,
        "status": st,
        "failure": if st == "failing" { r.map(|r| r.failure()).unwrap_or(Some("not synced yet".into())).map(Value::from).unwrap_or(Value::Null) } else { Value::Null },
        "notes": if e.notes.is_empty() { Value::Null } else { Value::from(e.notes.clone()) },
        "undeployable": if e.undeployable.is_empty() { Value::Null } else { Value::from(e.undeployable.clone()) },
        "not_launched": if e.not_launched.is_empty() { Value::Null } else { Value::from(e.not_launched.clone()) },
        "integration": opt_text(&e.integration),
        "ethereum": {
            "chain_id": e.chain,
            "address": e.address,
            "proxy": e.proxy,
            "sourcify": eth.get("match").cloned().unwrap_or(Value::Null),
            "source_url": eth.get("source_url").cloned().unwrap_or(Value::Null),
            "solc": eth.get("solc").cloned().unwrap_or(Value::Null),
            "optimizer_runs": eth.get("optimizer_runs").cloned().unwrap_or(Value::Null),
            "via_ir": eth.get("via_ir").cloned().unwrap_or(Value::Null),
            "compilation_target": eth.get("compilation_target").cloned().unwrap_or(Value::Null),
            "code_hash": eth.get("code_hash").cloned().unwrap_or(Value::Null),
        },
        "starknet": {
            "network": net.site_key(),
            "address": on_chain,
            "alias": d.filter(|_| !on_chain.is_null()).and_then(|d| d.evm_address.clone()),
            "deploy_tx": d.filter(|_| !on_chain.is_null()).and_then(|d| d.deploy_tx.clone()),
            "deploy_block": d.filter(|_| !on_chain.is_null()).and_then(|d| d.deploy_block),
            "entry_points": entry_points(v),
            // Address mode (hyperdrive.toml `[addresses]`, defaults when absent).
            "ethereum_accounts": v.pointer("/build/addresses/ethereum_accounts").cloned().unwrap_or(Value::Bool(false)),
            "contract_aliases": v.pointer("/build/addresses/contract_aliases").cloned().unwrap_or(Value::from("create")),
            "classes": classes,
            "build_seconds": v.pointer("/build/seconds").cloned().unwrap_or(Value::Null),
        },
        "check": {
            "tiers": tiers(v),
            "findings": findings,
        },
        // The solc JSON ABI (the Read, Write and Events tabs).
        "abi": v.get("abi").cloned().unwrap_or(Value::Null),
        "assumptions": v.pointer("/build/assumptions").cloned().unwrap_or(json!([])),
        "tests": { "diff_runs": diff_runs, "summary": summary_text },
        "gas": gas,
        "reproduce": reproduce,
        "attestations": attestations,
        "build": {
            "solc": v.pointer("/build/solc").cloned().unwrap_or(Value::Null),
            "inputs_hash": v.pointer("/inputs/hash").cloned().unwrap_or(Value::Null),
            "hyperdrive": v.get("hyperdrive").cloned().unwrap_or(Value::Null),
            "synced_at": r.map(|r| Value::from(r.synced_at.clone())).unwrap_or(Value::Null),
        },
    })
}

/// Write `index.json` and `contracts/<slug>.json` under `out`.
pub fn write(out: &Path, entries: &[Entry], registry: &Path, net: &NetworkState, generated_at: &str, hyperdrive: Value, sample: bool) -> Result<usize> {
    let dir = out.join("contracts");
    std::fs::create_dir_all(&dir).with_context(|| format!("creating {}", dir.display()))?;
    let mut sums = Vec::new();
    // Featured first, then catalog order.
    let mut order: Vec<&Entry> = entries.iter().collect();
    order.sort_by_key(|e| !e.featured);
    for e in order {
        let r = SyncResult::load(registry, &e.slug);
        sums.push(summary(e, r.as_ref(), net));
        let d = detail(e, r.as_ref(), net);
        std::fs::write(dir.join(format!("{}.json", e.slug)), serde_json::to_string_pretty(&d)? + "\n")?;
    }
    // Contracts no longer in the catalog.
    if let Ok(rd) = std::fs::read_dir(&dir) {
        for f in rd.flatten() {
            let name = f.file_name().to_string_lossy().into_owned();
            if let Some(slug) = name.strip_suffix(".json") {
                if !entries.iter().any(|e| e.slug == slug) {
                    let _ = std::fs::remove_file(f.path());
                }
            }
        }
    }
    let index = json!({
        "generated_at": generated_at,
        "sample": sample,
        "hyperdrive": hyperdrive,
        "network": net.site_key(),
        "registry_address": net.attestations,
        "networks": Value::Object([(net.site_key(), net.site_entry())].into_iter().collect()),
        "contracts": sums,
    });
    std::fs::write(out.join("index.json"), serde_json::to_string_pretty(&index)? + "\n")?;
    Ok(entries.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::state::{Attested, Deployed};

    fn entry() -> Entry {
        toml::from_str::<crate::catalog::Catalog>(
            "[[contract]]\nslug = \"c\"\nname = \"C\"\nprotocol = \"P\"\nkind = \"token\"\naddress = \"0x000000000022D473030F116dDEE9F6B43aC78BA3\"\n",
        )
        .unwrap()
        .contracts
        .remove(0)
    }

    fn result(ok: bool) -> SyncResult {
        SyncResult {
            synced_at: "2026-12-06T18:00:00Z".into(),
            verify: json!({
                "ethereum": { "match": "full", "solc": "0.8.17", "source_url": "u" },
                "check": { "clean": true, "tiers": { "exact": 10, "mapped": 2, "divergent": 0, "blocked": 0 },
                           "findings": [ { "code": "HD0100", "tier": "mapped", "title": "t", "file": "a.sol", "line": 3, "snippet": "x", "acknowledged": null } ] },
                "build": { "ok": ok, "fits": ok, "solc": "0.8.17", "error": if ok { Value::Null } else { json!("boom") }, "seconds": 1.5,
                           "classes": [ { "name": "C", "class_hash": "0xc1", "casm_felts": 100 } ],
                           "entry_points": [ { "signature": "f()", "entry_point": "f" } ],
                           "addresses": { "ethereum_accounts": false, "contract_aliases": "starknet", "mode": 3 }, "assumptions": [ { "id": "A-ALIAS", "text": "t" } ] },
            }),
            error: None,
            scenario: Some("scenarios/c.scenario".into()),
            tests: json!({ "scenarios": [ { "status": "pass" } ] }),
            bench: json!({ "calls": [ { "scenario": "C", "call": "deploy", "ok": true, "evm_gas": 1, "l2_gas": 2 },
                                       { "scenario": "C", "call": "f()", "ok": true, "evm_gas": 21000, "l2_gas": 500000, "typed_l2_gas": 600000 } ] }),
        }
    }

    #[test]
    fn statuses() {
        let e = entry();
        let mut net = NetworkState { network: "sepolia".into(), chain_id: Some("SN_SEPOLIA".into()), ..Default::default() };
        assert_eq!(summary(&e, None, &net)["status"], "failing");
        assert_eq!(summary(&e, Some(&result(false)), &net)["failure"], "boom");
        assert_eq!(summary(&e, Some(&result(true)), &net)["status"], "verified");
        let mut other = result(true);
        other.verify["build"]["solc"] = json!("0.8.38");
        assert_eq!(summary(&e, Some(&other), &net)["status"], "builds", "another solc never verifies");
        let mut d = Deployed { address: "0xa".into(), class_hash: "0xc1".into(), ..Default::default() };
        net.contracts.insert("c".into(), d.clone());
        assert_eq!(summary(&e, Some(&result(true)), &net)["status"], "verified", "deployed but not attested");
        d.attestations.push(Attested { id: 1, attester: "0xb".into(), time: "t".into(), kind: "rebuild".into(), ..Default::default() });
        net.contracts.insert("c".into(), d.clone());
        let s = summary(&e, Some(&result(true)), &net);
        assert_eq!(s["status"], "deployed");
        assert_eq!(s["starknet"]["address"], "0xa");
        assert_eq!(s["gas_headline"], json!({ "call": "f()", "evm_gas": 21000, "l2_gas": 500000 }));
        // A deployment of another class is not this build's.
        d.class_hash = "0xold".into();
        net.contracts.insert("c".into(), d);
        assert_eq!(summary(&e, Some(&result(true)), &net)["status"], "verified");
        assert!(summary(&e, Some(&result(true)), &net)["starknet"]["address"].is_null());
    }

    #[test]
    fn detail_follows_schema() {
        let e = entry();
        let net = NetworkState { network: "sepolia".into(), ..Default::default() };
        let d = detail(&e, Some(&result(true)), &net);
        for k in ["slug", "name", "protocol", "kind", "description", "status", "failure", "notes", "undeployable", "not_launched", "integration", "ethereum", "starknet", "check", "assumptions", "tests", "gas", "reproduce", "attestations"] {
            assert!(d.get(k).is_some(), "missing {k}");
        }
        assert!(d["integration"].is_null());
        let mut ie = entry();
        ie.integration = "a DON".into();
        assert_eq!(detail(&ie, Some(&result(true)), &net)["integration"], "a DON");
        assert_eq!(summary(&ie, Some(&result(true)), &net)["integration"], "a DON");
        assert_eq!(d["ethereum"]["sourcify"], "full");
        assert_eq!(d["starknet"]["classes"][0]["casm_felts"], 100);
        assert_eq!(d["tests"]["diff_runs"].as_array().unwrap().len(), 2);
        assert_eq!(d["tests"]["diff_runs"][1]["match"], true);
        assert_eq!(d["gas"][1]["l2_gas_typed"], 600000);
        assert_eq!(d["check"]["findings"][0]["line"], 3);
        assert_eq!(d["gas"][1]["ok"], true);
        let merged = merge_findings(&[json!({"code":"HD1","tier":"mapped","file":"a","line":1}), json!({"code":"HD1","tier":"mapped","file":"a","line":9}), json!({"code":"HD2","tier":"exact"})]);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0]["count"], 2);
        assert_eq!(merged[0]["line"], 1);
        assert_eq!(d["starknet"]["entry_points"]["f()"], "f");
        assert_eq!(d["starknet"]["contract_aliases"], "starknet");
        assert_eq!(d["starknet"]["ethereum_accounts"], false);
        assert_eq!(d["reproduce"], "hyperdrive verify 0x000000000022D473030F116dDEE9F6B43aC78BA3 --chain 1");
    }
}
