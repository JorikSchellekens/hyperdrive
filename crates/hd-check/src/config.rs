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
                let cfg = toml::from_str(&text).with_context(|| format!("parsing {}", candidate.display()))?;
                return Ok((cfg, Some(candidate)));
            }
            dir = d.parent();
        }
        Ok((Config::default(), None))
    }
}

impl Config {
    /// The link whose Ethereum address is `addr`.
    pub fn link_for(&self, addr: alloy_primitives::U256) -> Option<(&str, &Link)> {
        self.links.iter().find_map(|(n, l)| {
            let h = l.evm.trim().trim_start_matches("0x");
            let v = alloy_primitives::U256::from_str_radix(h, 16).ok()?;
            (v == addr).then_some((n.as_str(), l))
        })
    }
}
