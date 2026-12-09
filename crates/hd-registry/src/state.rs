//! registry/state/<network>.json: what `hdreg deploy` and `hdreg attest`
//! did on a Starknet network (git-tracked for public networks).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

#[derive(Debug, Default, Clone, Serialize, Deserialize, PartialEq)]
pub struct NetworkState {
    /// `sepolia`, `mainnet`, `devnet` or an RPC URL (hyperdrive's --network).
    pub network: String,
    /// Starknet chain id as a short string (`SN_SEPOLIA`), once known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub chain_id: Option<String>,
    /// HdAttestations on this network.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub attestations: Option<String>,
    /// HdRegistry (the alias registry the contracts were deployed with).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hd_registry: Option<String>,
    /// Public JSON-RPC endpoints for the explorer, tried in order (set by hand;
    /// default: the --network URL for a local network, else the site's list).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rpc: Vec<String>,
    #[serde(default)]
    pub contracts: BTreeMap<String, Deployed>,
}

#[derive(Debug, Default, Clone, Serialize, Deserialize, PartialEq)]
pub struct Deployed {
    pub address: String,
    /// The EVM address the contract sees as address(this).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evm_address: Option<String>,
    pub class_hash: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deploy_tx: Option<String>,
    /// Block number of `deploy_tx`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deploy_block: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registry: Option<String>,
    /// RFC 3339.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deployed_at: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub attestations: Vec<Attested>,    /// The catalog's `after` lines sent for this deployment (post-deploy
    /// wiring), as written in the catalog.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wired: Vec<String>,
}

#[derive(Debug, Default, Clone, Serialize, Deserialize, PartialEq)]
pub struct Attested {
    pub id: u64,
    pub attester: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tx: Option<String>,
    /// RFC 3339.
    pub time: String,
    pub kind: String,
    pub class_hash: String,
    pub config_hash: String,
    pub hyperdrive_commit: String,
}

impl NetworkState {
    /// Is this a local network (devnet)?
    pub fn is_local(&self) -> bool {
        self.network == "devnet" || self.network.contains("127.0.0.1") || self.network.contains("localhost")
    }

    /// The `index.networks` entry the explorer reads (SCHEMA.md).
    pub fn site_entry(&self) -> serde_json::Value {
        // A devnet reports SN_SEPOLIA as its chain id: it is still local.
        let (name, explorer) = match self.chain_id.as_deref() {
            _ if self.is_local() => ("Local devnet".to_string(), None),
            Some("SN_SEPOLIA") => ("Starknet Sepolia".to_string(), Some("https://sepolia.voyager.online")),
            Some("SN_MAIN") => ("Starknet".to_string(), Some("https://voyager.online")),
            _ => (self.network.clone(), None),
        };
        let rpc: Vec<String> = if !self.rpc.is_empty() {
            self.rpc.clone()
        } else if self.network.starts_with("http") {
            vec![self.network.clone()]
        } else if self.network == "devnet" {
            vec!["http://127.0.0.1:5050/rpc".into()]
        } else {
            Vec::new()
        };
        let chain_id = self.chain_id.as_ref().map(|c| format!("0x{}", hex::encode(c.as_bytes())));
        let mut e = serde_json::json!({
            "name": name,
            "chain_id": chain_id,
            "explorer": explorer,
            "registry": self.hd_registry,
            "attestations": self.attestations,
            "dev": self.is_local(),
        });
        if !rpc.is_empty() {
            e["rpc"] = rpc.into();
        }
        e
    }

    /// The network's key in the site data: `devnet` for a local network,
    /// else its chain id (`SN_SEPOLIA`, `SN_MAIN`), else its name.
    pub fn site_key(&self) -> String {
        if self.is_local() {
            return "devnet".into();
        }
        self.chain_id.clone().unwrap_or_else(|| self.network.clone())
    }
}

pub fn path(registry: &Path, network: &str) -> PathBuf {
    let safe: String = network.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' }).collect();
    registry.join("state").join(format!("{safe}.json"))
}

impl NetworkState {
    pub fn load(registry: &Path, network: &str) -> Result<NetworkState> {
        let p = path(registry, network);
        match std::fs::read_to_string(&p) {
            Ok(t) => serde_json::from_str(&t).with_context(|| format!("parsing {}", p.display())),
            Err(_) => Ok(NetworkState { network: network.to_string(), ..Default::default() }),
        }
    }

    pub fn save(&self, registry: &Path) -> Result<()> {
        let p = path(registry, &self.network);
        std::fs::create_dir_all(p.parent().unwrap())?;
        std::fs::write(&p, serde_json::to_string_pretty(self)? + "\n").with_context(|| format!("writing {}", p.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn saves_and_loads() {
        let dir = std::env::temp_dir().join(format!("hd-state-{}", std::process::id()));
        let mut s = NetworkState::load(&dir, "http://127.0.0.1:5050/rpc").unwrap();
        assert!(s.contracts.is_empty());
        s.contracts.insert("permit2".into(), Deployed { address: "0x1".into(), class_hash: "0x2".into(), ..Default::default() });
        s.save(&dir).unwrap();
        assert!(path(&dir, &s.network).ends_with("state/http___127_0_0_1_5050_rpc.json"));
        assert_eq!(NetworkState::load(&dir, &s.network).unwrap(), s);
        let e = NetworkState { network: "devnet".into(), chain_id: Some("SN_SEPOLIA".into()), ..Default::default() }.site_entry();
        assert_eq!(e["chain_id"], "0x534e5f5345504f4c4941");
        assert_eq!(e["dev"], true);
        assert_eq!(e["rpc"][0], "http://127.0.0.1:5050/rpc");
        assert_eq!(e["name"], "Local devnet");
        assert!(e["explorer"].is_null());
        let sep = NetworkState { network: "sepolia".into(), chain_id: Some("SN_SEPOLIA".into()), ..Default::default() };
        assert_eq!(sep.site_key(), "SN_SEPOLIA");
        assert_eq!(sep.site_entry()["dev"], false);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
