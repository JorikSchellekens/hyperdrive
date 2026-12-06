//! `hyperdrive attestations`: the network's HdAttestations registry
//! (registry/cairo/attestations.cairo). `deploy` creates it once per
//! network (the deploying account becomes its owner); `show` lists the
//! attestations of an Ethereum or Starknet address; `feature` and `revoke`
//! are the owner's curation.

use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail};
use hd_registry::attest::{self, Attestation};
use serde_json::{Value, json};
use starknet_rust::accounts::Account;
use starknet_rust::contract::{ContractFactory, UdcSelector};
use starknet_rust::core::types::{Call, Felt};
use starknet_rust::core::utils::get_selector_from_name;

use crate::cmd::deploy::{self, Ledger, hexf};
use crate::net::{self, AccountSpec, Client, Net, State};
use crate::ui;

/// Compile HdAttestations into ~/.hyperdrive/attestations/; returns (sierra, casm) paths.
pub fn class_files() -> Result<(PathBuf, PathBuf)> {
    let corelib = crate::pipeline::corelib()?;
    let project = hd_cairo::Project { name: "hd_attest".into(), files: attest::project_files() };
    let art = crate::cmd::build::classes(&project, &corelib, &[attest::CONTRACT_PATH.to_string()])?.remove(0);
    let dir = hd_solc::home()?.join("attestations");
    std::fs::create_dir_all(&dir)?;
    let (s, c) = (dir.join("HdAttestations.contract_class.json"), dir.join("HdAttestations.compiled_contract_class.json"));
    std::fs::write(&s, &art.sierra_json)?;
    std::fs::write(&c, &art.casm_json)?;
    Ok((s, c))
}

fn registry_of(state: &State, net: &Net, given: Option<&str>) -> Result<Felt> {
    let r = match given {
        Some(r) => r.to_string(),
        None => state
            .networks
            .get(&net.key)
            .and_then(|n| n.attestations.clone())
            .with_context(|| format!("no attestation registry recorded for `{}`; pass --registry or run `hyperdrive attestations deploy`", net.key))?,
    };
    Felt::from_hex(&r).map_err(|_| anyhow!("`{r}` is not a Starknet address"))
}

/// `deploy`: declare HdAttestations and deploy it, unless the network has the recorded one.
pub fn deploy(network: &str, spec: AccountSpec, json_out: bool) -> Result<bool> {
    let (sierra, casm) = class_files()?;
    let class = deploy::class_hash_of(&sierra)?;
    deploy::runtime()?.block_on(async {
        let mut state = State::load()?;
        let net = Net::resolve(network, &state)?;
        let client = net.client()?;
        let chain = net::call_chain_id(&client, &net).await?;
        if let Some(r) = state.networks.get(&net.key).and_then(|n| n.attestations.clone()) {
            let r = Felt::from_hex(&r)?;
            if net::class_at(&client, r).await? == Some(class) {
                let owner = net::call(&client, r, "owner", vec![]).await.map_err(|e| anyhow!("owner: {e}"))?;
                ui::row("registry", "HdAttestations", &format!("{} (already deployed, owner {})", hexf(r), hexf(owner[0])));
                if json_out {
                    println!("{}", json!({ "address": hexf(r), "class_hash": hexf(class), "owner": hexf(owner[0]), "existing": true }));
                }
                return Ok(true);
            }
        }
        let (acct, who) = net::account(&spec, &net, &client, chain).await?;
        ui::row("account", "", &who);
        let mut ledger = Ledger::default();
        let class = deploy::declare(&acct, &client, &sierra, &casm, "HdAttestations", &mut ledger).await?;
        let owner = acct.address();
        let factory = ContractFactory::new_with_udc(class, &acct, UdcSelector::New);
        let d = factory.deploy_v3(vec![owner], deploy::random_salt(), false);
        let addr = d.deployed_address();
        let sent = net::retry_stale(|| d.send()).await.map_err(|e| deploy::tx_error("deploying HdAttestations", e))?;
        net::wait(&client, sent.transaction_hash).await?;
        ui::row("deploy", "HdAttestations", &format!("{} (owner {})", hexf(addr), hexf(owner)));
        state.networks.entry(net.key.clone()).or_default().attestations = Some(hexf(addr));
        state.save()?;
        if json_out {
            println!("{}", json!({ "address": hexf(addr), "class_hash": hexf(class), "owner": hexf(owner), "tx": hexf(sent.transaction_hash), "existing": false }));
        }
        Ok(true)
    })
}

async fn get(client: &Client, reg: Felt, id: u64) -> Result<Attestation> {
    let r = net::call(client, reg, "get", vec![Felt::from(id)]).await.map_err(|e| anyhow!("get({id}): {e}"))?;
    Attestation::from_felts(id, &r)
}

pub fn to_json(a: &Attestation) -> Value {
    let c = &a.claim;
    json!({
        "id": a.id,
        "chain_id": c.chain_id,
        "eth_address": alloy_primitives::Address::from(c.eth_address).to_checksum(None),
        "code_hash": format!("0x{}", alloy_primitives::hex::encode(c.code_hash)),
        "starknet_address": if c.starknet_address == Felt::ZERO { Value::Null } else { json!(hexf(c.starknet_address)) },
        "main_class": hexf(c.main_class),
        "classes_hash": hexf(c.classes_hash),
        "hyperdrive_version": c.hyperdrive_version,
        "hyperdrive_commit": c.hyperdrive_commit,
        "config_hash": hexf(c.config_hash),
        "kind": c.kind,
        "attester": hexf(a.attester),
        "timestamp": a.timestamp,
        "featured": a.featured,
        "revoked": a.revoked,
    })
}

/// `show <address>`: an Ethereum address (160 bits, with --chain) or a Starknet one; `featured` for the featured list.
pub fn show(what: &str, chain: u64, network: &str, registry: Option<&str>, json_out: bool) -> Result<bool> {
    deploy::runtime()?.block_on(async {
        let state = State::load()?;
        let net = Net::resolve(network, &state)?;
        let reg = registry_of(&state, &net, registry)?;
        let client = net.client()?;
        let ids = if what == "featured" {
            net::call(&client, reg, "featured", vec![]).await
        } else {
            let f = Felt::from_hex(what).map_err(|_| anyhow!("`{what}` is not an address"))?;
            if what.trim_start_matches("0x").len() <= 40 {
                net::call(&client, reg, "by_ethereum", vec![Felt::from(chain), f]).await
            } else {
                net::call(&client, reg, "by_starknet", vec![f]).await
            }
        }
        .map_err(|e| anyhow!("attestation registry: {e}"))?;
        let mut out = Vec::new();
        for id in attest::ids(&ids)? {
            out.push(get(&client, reg, id).await?);
        }
        if json_out {
            println!("{}", serde_json::to_string_pretty(&json!({ "registry": hexf(reg), "attestations": out.iter().map(to_json).collect::<Vec<_>>() }))?);
        } else {
            ui::row("registry", "", &hexf(reg));
            if out.is_empty() {
                ui::row("", "", "no attestations");
            }
            for a in &out {
                let flags = [(a.featured, "featured"), (a.revoked, "REVOKED")].iter().filter(|f| f.0).map(|f| f.1).collect::<Vec<_>>().join(", ");
                ui::row(
                    &format!("#{}", a.id),
                    &format!("{:?}", a.claim.kind).to_lowercase(),
                    &format!(
                        "{} -> {} class {} by {} (hyperdrive {} {}) {flags}",
                        alloy_primitives::Address::from(a.claim.eth_address).to_checksum(None),
                        hexf(a.claim.starknet_address),
                        hexf(a.claim.main_class),
                        hexf(a.attester),
                        a.claim.hyperdrive_version,
                        a.claim.hyperdrive_commit
                    ),
                );
            }
        }
        Ok(true)
    })
}

/// Owner: `set_featured(id, on)` or `set_revoked(id, on, reason)`.
pub fn curate(entry: &str, id: u64, on: bool, reason: Option<&str>, network: &str, spec: AccountSpec, registry: Option<&str>) -> Result<bool> {
    deploy::runtime()?.block_on(async {
        let state = State::load()?;
        let net = Net::resolve(network, &state)?;
        let reg = registry_of(&state, &net, registry)?;
        let client = net.client()?;
        let chain = net::call_chain_id(&client, &net).await?;
        let (acct, who) = net::account(&spec, &net, &client, chain).await?;
        let owner = net::call(&client, reg, "owner", vec![]).await.map_err(|e| anyhow!("owner: {e}"))?;
        if owner.first() != Some(&acct.address()) {
            bail!("{who} is not the registry owner ({})", hexf(owner.first().copied().unwrap_or_default()));
        }
        let on_f = if on { Felt::ONE } else { Felt::ZERO };
        let mut calldata = vec![Felt::from(id), on_f];
        if entry == "set_revoked" {
            calldata.push(attest::short_string(reason.unwrap_or(""))?);
        }
        let call = Call { to: reg, selector: get_selector_from_name(entry)?, calldata };
        let mut ledger = Ledger::default();
        deploy::execute(&acct, &client, vec![call], &format!("{entry}({id}, {on})"), &mut ledger).await?;
        Ok(true)
    })
}
