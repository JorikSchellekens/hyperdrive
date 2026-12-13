//! `hyperdrive.toml`: the recorded decisions that become the hypotheses of
//! the correctness theorem.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

pub const FILE: &str = "hyperdrive.toml";

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    /// Divergent findings the developer accepted, with their reason.
    #[serde(default)]
    pub acknowledge: BTreeMap<String, String>,
    /// Deployment profiles by name.
    #[serde(default)]
    pub profile: BTreeMap<String, Profile>,
    /// Hard-coded addresses and what they resolve to on Starknet.
    #[serde(default)]
    pub links: BTreeMap<String, Link>,
    /// Class splitting of contracts over Starknet's class size limit.
    #[serde(default)]
    pub split: Split,
    /// How mapping and array storage slots are computed.
    #[serde(default)]
    pub storage: Storage,
    /// The class's Starknet ABI.
    #[serde(default)]
    pub abi: Abi,
    /// How Starknet addresses become the 160-bit addresses the contract sees.
    #[serde(default)]
    pub addresses: Addresses,
    /// Which algorithms the bls12-381 and bn254 precompiles use.
    #[serde(default)]
    pub precompiles: Precompiles,
    /// Contracts whose EVM creation code may reach create/create2 as raw
    /// init code (`[create] stored`).
    #[serde(default, skip_serializing_if = "Create::is_empty")]
    pub create: Create,
    /// Other TOML files whose `[links]` this project uses, relative to this
    /// file (e.g. hyperdrive's registry/native/sepolia.toml for Starknet's
    /// native tokens). Only their `[links]` are read; a link this file
    /// names itself wins.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub include: Vec<String>,
}

/// `[create]`: creation from stored creation code (SPEC.md, Calls,
/// "Stored creation code"; rt::create::stored_of).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Create {
    /// Contracts (Solidity names, in this project's sources) whose EVM
    /// creation code the contract receives at run time as raw init code, as
    /// a factory does that reads the code back from code-data contracts
    /// (BaseSplitCodeFactory) and appends constructor arguments. Each is
    /// built with the contract and declared by `deploy`; `create` of init
    /// code that starts with one of these codes deploys its class.
    #[serde(default)]
    pub stored: Vec<String>,
}

impl Create {
    pub fn is_empty(&self) -> bool {
        self.stored.is_empty()
    }
}

/// `[precompiles]` (SPEC.md section 5, "Subgroup checks and cofactor
/// clearing").
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Precompiles {
    /// The subgroup checks of G1MSM, G2MSM, PAIRING_CHECK, KZG point
    /// evaluation and the bn254 pairing test [r]q = O, and MAP_FP2_TO_G2
    /// clears the cofactor by [h_eff]: the definitions, proved in Lean with
    /// no hypothesis. Default false: the endomorphism checks (Scott; El
    /// Housni-Guillevic-Piellard) and the h(psi) clearing, cheaper, also
    /// proved in Lean with no hypothesis to compute the definitions.
    #[serde(default)]
    pub proved_g2: bool,
}

/// `[addresses]`: the address mode (SPEC.md, "Addresses").
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Addresses {
    /// Accounts that claimed an Ethereum address in the registry are seen
    /// at that address (msg.sender, tx.origin, address arguments). Default
    /// false: every account is the low 160 bits of its Starknet address,
    /// claims are ignored, and `msg.sender` of the transaction's account
    /// needs no registry call.
    #[serde(default)]
    pub ethereum_accounts: bool,
    /// `"create"` (default): a contract's 160-bit address is the one the
    /// EVM's CREATE or CREATE2 would give it. `"starknet"`: the low 160 bits
    /// of its Starknet address, so mapping a Starknet address to 160 bits
    /// never needs the registry.
    #[serde(default)]
    pub contract_aliases: ContractAliases,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ContractAliases {
    #[default]
    Create,
    Starknet,
}

impl Addresses {
    /// The mode bits the runtime and the registry use (rt::alias): bit 0
    /// set = accounts are their low 160 bits (claims ignored), bit 1 set =
    /// contracts are the low 160 bits of their Starknet address. 0 is
    /// `ethereum_accounts = true` with CREATE aliases.
    pub fn mode(&self) -> u8 {
        u8::from(!self.ethereum_accounts) | (u8::from(self.contract_aliases == ContractAliases::Starknet) << 1)
    }

    pub fn starknet_aliases(&self) -> bool {
        self.contract_aliases == ContractAliases::Starknet
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Abi {
    /// Typed entry points per Solidity function (`transfer(to:
    /// ContractAddress, amount: u256)`) and a typed constructor, next to
    /// `__evm_call`. Default true; false keeps only the EVM-style entry
    /// points (smaller classes).
    #[serde(default = "yes")]
    pub typed: bool,
}

impl Default for Abi {
    fn default() -> Self {
        Abi { typed: true }
    }
}

fn yes() -> bool {
    true
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Storage {
    /// `"auto"` (default): Poseidon slots where the contract allows them
    /// (HD0123); `"keccak"`: always solc's keccak256 slots.
    #[serde(default)]
    pub slots: SlotsSetting,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SlotsSetting {
    #[default]
    Auto,
    Keccak,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Split {
    /// Function signatures to keep in the main class, e.g.
    /// `"transfer(address,uint256)"`: calls to them skip the library call a
    /// part class costs. Common token functions are kept by default.
    #[serde(default)]
    pub main: Vec<String>,
    /// Split until every class's Sierra class JSON (as the gateway measures
    /// `max_contract_class_object_size`) is at most this many bytes, below
    /// the published 4,089,446-byte limit less its margin.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_class_bytes: Option<usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    /// Token that stands in for msg.value (symbol or address).
    pub native_value: Option<String>,
    /// Address of the hyperdrive alias registry on this network.
    pub alias_registry: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Link {
    /// The Ethereum address as written in the source.
    pub evm: String,
    /// Starknet address of an existing native contract.
    pub native: Option<String>,
    /// Adapter used when calling a native contract (planned).
    pub adapter: Option<String>,
    /// Contract compiled with hyperdrive and deployed at the link, e.g. `PriceFeed`.
    pub translate: Option<String>,
}

impl Config {
    /// Find `hyperdrive.toml` in `start` or any parent directory.
    pub fn discover(start: &Path) -> Result<(Config, Option<PathBuf>)> {
        let mut dir = if start.is_dir() { Some(start) } else { start.parent() };
        while let Some(d) = dir {
            let candidate = d.join(FILE);
            if candidate.exists() {
                let text = std::fs::read_to_string(&candidate)?;
                let mut cfg: Config = toml::from_str(&text).with_context(|| format!("parsing {}", candidate.display()))?;
                cfg.merge_includes(d)?;
                return Ok((cfg, Some(candidate)));
            }
            dir = d.parent();
        }
        Ok((Config::default(), None))
    }
}

impl Config {
    /// Add the `[links]` of every `include` file (paths relative to `dir`)
    /// that this config does not name itself.
    pub fn merge_includes(&mut self, dir: &Path) -> Result<()> {
        for inc in self.include.clone() {
            let p = dir.join(&inc);
            let text = std::fs::read_to_string(&p).with_context(|| format!("include `{inc}`: reading {}", p.display()))?;
            let other: Config = toml::from_str(&text).with_context(|| format!("include `{inc}`: parsing {}", p.display()))?;
            for (name, link) in other.links {
                self.links.entry(name).or_insert(link);
            }
        }
        Ok(())
    }

    /// The link whose Ethereum address is `addr`.
    pub fn link_for(&self, addr: alloy_primitives::U256) -> Option<(&str, &Link)> {
        self.links.iter().find_map(|(n, l)| {
            let h = l.evm.trim().trim_start_matches("0x");
            let v = alloy_primitives::U256::from_str_radix(h, 16).ok()?;
            (v == addr).then_some((n.as_str(), l))
        })
    }
}

#[cfg(test)]
mod include_tests {
    use super::*;

    /// `include` adds the links of another file; the project's own entry for
    /// the same name wins, and only `[links]` are taken from the include.
    #[test]
    fn include_merges_links() {
        let dir = std::env::temp_dir().join(format!("hd-include-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(
            dir.join("sub/native.toml"),
            "[links]\nSTRK = { evm = \"0x01\", native = \"0x0a\", adapter = \"I\" }\nETH = { evm = \"0x02\", native = \"0x0b\", adapter = \"I\" }\n[addresses]\nethereum_accounts = true\n",
        )
        .unwrap();
        std::fs::write(dir.join(FILE), "include = [\"sub/native.toml\"]\n[links]\nETH = { evm = \"0x03\", native = \"0x0c\" }\n").unwrap();
        let (c, _) = Config::discover(&dir).unwrap();
        assert_eq!(c.links["STRK"].native.as_deref(), Some("0x0a"));
        assert_eq!(c.links["ETH"].evm, "0x03");
        assert!(!c.addresses.ethereum_accounts);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
