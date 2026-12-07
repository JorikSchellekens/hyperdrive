//! Native Cairo baselines for `hyperdrive bench`.
//!
//! Each contract kind hyperdrive compiles (ERC20, ERC721, ERC4626, ERC1155,
//! Governor) gets a native Starknet counterpart built from OpenZeppelin
//! Contracts for Cairo (fetched once, sha256-pinned, into `~/.hyperdrive`)
//! and compiled with the same embedded Cairo compiler. The contracts
//! (bench/native/*.cairo) are the usual component presets: no custom code
//! beyond wiring, a mint and the hooks the components require.
//!
//! They run on the same runner as the compiled contracts, through the same
//! harness entry point, so the measured steps include the same harness
//! overhead, and they are priced by the same cost model (crate::cost).
//! Every actor is an OpenZeppelin account contract, so safe transfers make
//! the receiver check a real Starknet account answers. Event data is counted
//! for the called contract only, as for compiled calls.

use std::path::Path;

use anyhow::{Context, Result};
use hd_cairo::{Chain, Dep, Project};
use starknet_types_core::felt::Felt;

use crate::cmd::run::CallCost;

/// (contract name, module, source) of each native class.
const SOURCES: &[(&str, &str, &str)] = &[
    ("NativeAccount", "native_account", include_str!("../../../bench/native/native_account.cairo")),
    ("NativeERC20", "native_erc20", include_str!("../../../bench/native/native_erc20.cairo")),
    ("NativeERC721", "native_erc721", include_str!("../../../bench/native/native_erc721.cairo")),
    ("NativeERC4626", "native_erc4626", include_str!("../../../bench/native/native_erc4626.cairo")),
    ("NativeERC1155", "native_erc1155", include_str!("../../../bench/native/native_erc1155.cairo")),
    ("NativeVotesToken", "native_votes_token", include_str!("../../../bench/native/native_votes_token.cairo")),
    ("NativeGovernor", "native_governor", include_str!("../../../bench/native/native_governor.cairo")),
];

/// One measured native call.
pub struct NativeCall {
    /// Contract kind: ERC20, ERC721, ERC4626, ERC1155, Governor.
    pub kind: &'static str,
    /// Native entry point.
    pub op: &'static str,
    pub cost: CallCost,
}

pub struct Native {
    pub calls: Vec<NativeCall>,
    /// (class, CASM bytecode felts).
    pub classes: Vec<(String, usize)>,
}

impl Native {
    /// CASM felts of the native class implementing `kind`.
    pub fn class_size(&self, kind: &str) -> Option<usize> {
        let class = format!("Native{kind}");
        self.classes.iter().find(|(c, _)| *c == class).map(|(_, n)| *n)
    }
}

/// OpenZeppelin Contracts for Cairo, fetched on first use.
fn oz_cairo() -> Result<std::path::PathBuf> {
    let mut said = false;
    hd_cairo::toolchain::ensure_oz_cairo(&mut |_, _| {
        if !said {
            crate::ui::step("Fetching", &format!("OpenZeppelin Contracts for Cairo {} (one-time, sha256-verified)", hd_cairo::toolchain::OZ_CAIRO_VERSION));
            said = true;
        }
    })
}

/// Compile the native classes and measure each baseline call.
pub fn measure(corelib: &Path) -> Result<Native> {
    let oz = oz_cairo()?;
    let deps: Vec<Dep> = hd_cairo::toolchain::OZ_PACKAGES
        .iter()
        .map(|(name, dir)| Dep { name: name.to_string(), src: oz.join(dir).join("src"), edition: hd_cairo::toolchain::OZ_CAIRO_EDITION.into() })
        .collect();
    let lowered: Vec<hd_lower::Lowered> =
        SOURCES.iter().map(|(name, module, src)| hd_lower::Lowered { name: name.to_string(), module: module.to_string(), source: src.to_string(), ctor_abi: Vec::new(), entries: Vec::new(), skipped: Vec::new() }).collect();
    let dir = std::env::temp_dir().join(format!("hyperdrive-native-{}", std::process::id()));
    let project = Project { name: "hd_native".into(), files: hd_lower::project_files(&lowered, true, false, 1, false) };
    project.write_with_deps(&dir, &deps)?;
    let result = (|| {
        let paths: Vec<String> = SOURCES.iter().map(|(name, module, _)| format!("hd_native::{module}::{name}")).collect();
        let refs: Vec<&str> = paths.iter().map(String::as_str).collect();
        let arts = hd_cairo::contract_classes_in_dir(&dir, corelib, &refs).context("compiling the native baselines")?;
        let classes = SOURCES.iter().zip(arts).map(|((name, _, _), a)| (name.to_string(), a.casm_len)).collect();
        let compiled = hd_cairo::compile(&dir, corelib).context("compiling the native baselines for the runner")?;
        let calls = run(Chain::new(compiled)?)?;
        Ok(Native { calls, classes })
    })();
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn u256(v: u128) -> [Felt; 2] {
    [Felt::from(v), Felt::ZERO]
}

/// Cairo `ByteArray` serialization: full 31-byte words, pending word, pending length.
fn byte_array(s: &str) -> Vec<Felt> {
    let b = s.as_bytes();
    let full = b.len() / 31;
    let mut out = vec![Felt::from(full as u64)];
    for w in b.chunks(31).take(full) {
        out.push(Felt::from_bytes_be_slice(w));
    }
    let rest = &b[full * 31..];
    out.push(Felt::from_bytes_be_slice(rest));
    out.push(Felt::from(rest.len() as u64));
    out
}

struct Runner {
    chain: Chain,
    calls: Vec<NativeCall>,
    salt: u64,
}

impl Runner {
    fn deploy(&mut self, class: &str, args: &[Felt]) -> Result<Felt> {
        let i = SOURCES.iter().position(|(n, _, _)| *n == class).context("unknown native class")?;
        let hash = self.chain.classes[i];
        self.salt += 1;
        let salt = self.salt;
        let addr = self.chain.deploy_raw(hash, Felt::ONE, salt, args).with_context(|| format!("deploying {class}"))?;
        // The constructor's events are not part of any measured call.
        self.chain.drain_events(addr)?;
        Ok(addr)
    }

    /// An unmeasured setup call.
    fn setup(&mut self, from: Felt, to: Felt, entry: &str, args: &[Felt]) -> Result<()> {
        self.chain.invoke(from, to, entry, args)?;
        self.chain.drain_events(to)?;
        Ok(())
    }

    /// A measured call; returns its result felts.
    fn measure(&mut self, kind: &'static str, op: &'static str, from: Felt, to: Felt, args: &[Felt]) -> Result<Vec<Felt>> {
        let (out, usage) = self.chain.invoke_measured(from, to, op, args).with_context(|| format!("native {kind} {op}"))?;
        let events = self.chain.drain_events(to)?;
        let cost = CallCost {
            label: format!("native {kind} {op}"),
            ok: true,
            evm_gas: None,
            usage,
            calldata_felts: args.len(),
            event_keys: events.iter().map(|e| e.keys.len()).sum(),
            event_data: events.iter().map(|e| e.data.len()).sum(),
            profile: Vec::new(),
            typed: None,
        };
        self.calls.push(NativeCall { kind, op, cost });
        Ok(out)
    }
}

/// The baseline calls, mirroring the compiled scenarios (examples/Token,
/// tests/oz HyperToken, HyperNFT, Vault4626, Multi; Governor like Gov.sol).
fn run(chain: Chain) -> Result<Vec<NativeCall>> {
    let mut r = Runner { chain, calls: Vec::new(), salt: 0 };
    let mut acct = Vec::new();
    for key in 1..=4u64 {
        acct.push(r.deploy("NativeAccount", &[Felt::from(0x1000 + key)])?);
    }
    let (alice, bob, carol, dave) = (acct[0], acct[1], acct[2], acct[3]);

    // ERC20: like Token.scenario / HyperToken.scenario.
    let mut args = vec![alice, alice];
    args.extend(u256(1_000_000));
    let t = r.deploy("NativeERC20", &args)?;
    r.measure("ERC20", "balance_of", alice, t, &[alice])?;
    r.measure("ERC20", "transfer", alice, t, &[bob, Felt::from(100u64), Felt::ZERO])?;
    r.measure("ERC20", "approve", alice, t, &[dave, Felt::from(50u64), Felt::ZERO])?;
    r.measure("ERC20", "transfer_from", dave, t, &[alice, dave, Felt::from(20u64), Felt::ZERO])?;

    // ERC721: like HyperNFT.scenario.
    let n = r.deploy("NativeERC721", &[alice])?;
    let mut args = vec![bob];
    args.extend(byte_array("a.json"));
    r.measure("ERC721", "mint", alice, n, &args)?;
    let mut args = vec![bob];
    args.extend(byte_array("c.json"));
    r.setup(alice, n, "mint", &args)?;
    r.measure("ERC721", "approve", bob, n, &[carol, Felt::ZERO, Felt::ZERO])?;
    r.measure("ERC721", "transfer_from", carol, n, &[bob, dave, Felt::ZERO, Felt::ZERO])?;
    r.measure("ERC721", "safe_transfer_from", bob, n, &[bob, carol, Felt::ONE, Felt::ZERO, Felt::ZERO])?;
    r.measure("ERC721", "owner_of", alice, n, &[Felt::ONE, Felt::ZERO])?;
    r.measure("ERC721", "balance_of", alice, n, &[dave])?;

    // ERC4626: like Vault4626 (Shares over Asset).
    let mut args = vec![alice, alice];
    args.extend(u256(10u128.pow(24)));
    let asset = r.deploy("NativeERC20", &args)?;
    let v = r.deploy("NativeERC4626", &[asset])?;
    let mut args = vec![v];
    args.extend(u256(1_000_000));
    r.setup(alice, asset, "approve", &args)?;
    r.measure("ERC4626", "deposit", alice, v, &[Felt::from(1000u64), Felt::ZERO, alice])?;
    r.measure("ERC4626", "withdraw", alice, v, &[Felt::from(300u64), Felt::ZERO, alice, alice])?;
    r.measure("ERC4626", "redeem", alice, v, &[Felt::from(200u64), Felt::ZERO, alice, alice])?;

    // ERC1155: like Multi (Items).
    let m = r.deploy("NativeERC1155", &[alice])?;
    r.measure("ERC1155", "safe_transfer_from", alice, m, &[alice, bob, Felt::ONE, Felt::ZERO, Felt::from(10u64), Felt::ZERO, Felt::ZERO])?;
    r.measure("ERC1155", "balance_of", alice, m, &[bob, Felt::ONE, Felt::ZERO])?;
    r.measure("ERC1155", "set_approval_for_all", alice, m, &[carol, Felt::ONE])?;
    r.measure(
        "ERC1155",
        "safe_batch_transfer_from",
        carol,
        m,
        &[alice, bob, Felt::ONE, Felt::ONE, Felt::ZERO, Felt::ONE, Felt::from(5u64), Felt::ZERO, Felt::ZERO],
    )?;

    // Governor: like Gov.sol (block-number clock, delay 1, period 50).
    let mut args = vec![alice];
    args.extend(u256(1_000_000));
    let vt = r.deploy("NativeVotesToken", &args)?;
    r.setup(alice, vt, "delegate", &[alice])?;
    r.chain.number += 1;
    let g = r.deploy("NativeGovernor", &[vt])?;
    // One call (the token's `name`), described as "Proposal #1".
    let mut args = vec![Felt::ONE, vt, hd_cairo::selector("name"), Felt::ZERO];
    args.extend(byte_array("Proposal #1"));
    let out = r.measure("Governor", "propose", alice, g, &args)?;
    let id = *out.first().context("propose returned no proposal id")?;
    // Voting starts after the snapshot (proposal block + delay).
    r.chain.number += 2;
    r.measure("Governor", "cast_vote", alice, g, &[id, Felt::ONE])?;
    Ok(r.calls)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_array_serialization() {
        // "a.json": no full words, the pending word, its length.
        assert_eq!(byte_array("a.json"), vec![Felt::ZERO, Felt::from_bytes_be_slice(b"a.json"), Felt::from(6u64)]);
        let b = byte_array(&"x".repeat(40));
        assert_eq!(b.len(), 4);
        assert_eq!(b[0], Felt::ONE);
        assert_eq!(b[3], Felt::from(9u64));
    }
}
