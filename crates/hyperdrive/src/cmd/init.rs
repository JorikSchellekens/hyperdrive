//! `hyperdrive init`: scaffold a project, or set hyperdrive up inside an
//! existing Foundry project (whose layout, remappings and tests it keeps).

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use crate::ui;

const HYPERDRIVE_TOML: &str = r#"# hyperdrive's decisions for this project. They become the hypotheses of
# the correctness certificate (`hyperdrive prove`). Reference: README.md and
# `hyperdrive explain <CODE>`.

# Divergent findings you accept, each with your reason. `hyperdrive build`
# refuses unacknowledged ones. Example:
#   HD0151 = "deadlines in seconds; Starknet block time is fine for that"
[acknowledge]

# Hard-coded addresses the code calls, and what they become on Starknet.
# Example:
#   FEED = { evm = "0x5f4eC3Df9cbd43714FE2740f5E3616155c5b8419", translate = "PriceFeed" }
[links]

# How Starknet addresses become 160-bit addresses (docs/guide.md). By
# default an account is the low 160 bits of its Starknet address and
# msg.sender of the transaction's account costs no registry call. Set
# ethereum_accounts = true to see accounts that claimed their Ethereum
# address in the registry at that address (one registry call per lookup).
# contract_aliases = "starknet" makes contracts the low 160 bits of their
# Starknet address instead of their CREATE address: no registry call to map
# any Starknet address, but CREATE2 addresses differ from Ethereum's.
[addresses]
# ethereum_accounts = false
# contract_aliases = "create"
"#;

const FOUNDRY_TOML: &str = r#"[profile.default]
src = "src"
test = "test"
out = "out"
libs = ["lib"]
"#;

const GITIGNORE: &str = "out/\ncache/\n";

const COUNTER_SOL: &str = r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

contract Counter {
    uint256 public number;
    address public owner;

    event NumberSet(address indexed by, uint256 number);

    error NotOwner(address caller);

    constructor() {
        owner = msg.sender;
    }

    function setNumber(uint256 newNumber) public {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        number = newNumber;
        emit NumberSet(msg.sender, newNumber);
    }

    function increment() public {
        number++;
    }
}
"#;

const COUNTER_T_SOL: &str = r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Counter} from "../src/Counter.sol";

contract CounterTest is Test {
    Counter counter;
    address alice = makeAddr("alice");

    function setUp() public {
        counter = new Counter();
        counter.setNumber(1);
    }

    function test_Increment() public {
        counter.increment();
        assertEq(counter.number(), 2);
    }

    function testFuzz_SetNumber(uint256 x) public {
        counter.setNumber(x);
        assertEq(counter.number(), x);
    }

    function test_RevertWhen_CallerIsNotOwner() public {
        vm.prank(alice);
        vm.expectRevert(abi.encodeWithSelector(Counter.NotOwner.selector, alice));
        counter.setNumber(7);
    }

    function test_EmitsNumberSet() public {
        vm.expectEmit();
        emit Counter.NumberSet(address(this), 7);
        counter.setNumber(7);
    }
}
"#;

const COUNTER_SCENARIO: &str = r#"# `hyperdrive test` runs these calls on the compiled Cairo and on the EVM,
# and compares returns, reverts, events, storage and balances.
deploy
increment()
number()
setNumber(42)
bob: setNumber(5)       # reverts: bob is not the owner
number()
"#;

/// Write `text` to `dir/rel` unless it exists (or `force`). Returns whether it wrote.
fn write(dir: &Path, rel: &str, text: &str, force: bool, made: &mut Vec<String>, kept: &mut Vec<String>) -> Result<()> {
    let p = dir.join(rel);
    if p.exists() && !force {
        kept.push(rel.to_string());
        return Ok(());
    }
    if let Some(parent) = p.parent() {
        std::fs::create_dir_all(parent)?;
    }
    std::fs::write(&p, text).with_context(|| format!("writing {}", p.display()))?;
    made.push(rel.to_string());
    Ok(())
}

pub fn run(dir: Option<&Path>, force: bool) -> Result<()> {
    let dir: PathBuf = dir.map(Path::to_path_buf).unwrap_or_else(|| PathBuf::from("."));
    if dir.is_file() {
        bail!("{} is a file; give a directory to create the project in", dir.display());
    }
    std::fs::create_dir_all(&dir)?;
    let (mut made, mut kept) = (Vec::new(), Vec::new());
    let foundry = dir.join("foundry.toml").exists();
    write(&dir, "hyperdrive.toml", HYPERDRIVE_TOML, force, &mut made, &mut kept)?;
    let first_contract;
    if foundry {
        // An existing Foundry project: keep its layout and files.
        let f = crate::project::Foundry::read(&dir);
        let mut sols: Vec<PathBuf> = std::fs::read_dir(dir.join(&f.src))
            .map(|es| es.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "sol")).collect())
            .unwrap_or_default();
        sols.sort();
        first_contract = sols.first().map(|p| format!("{}/{}", f.src, p.file_name().unwrap().to_string_lossy()));
        let gi = dir.join(".gitignore");
        let ignored = std::fs::read_to_string(&gi).unwrap_or_default();
        if !ignored.lines().any(|l| l.trim() == "out/" || l.trim() == "/out" || l.trim() == "out") {
            std::fs::write(&gi, format!("{ignored}{}out/\n", if ignored.is_empty() || ignored.ends_with('\n') { "" } else { "\n" }))?;
            made.push(".gitignore (added out/)".into());
        }
        ui::header(&format!("hyperdrive in the Foundry project {}", ui::tilde(&dir.canonicalize()?)));
        eprintln!("  sources in {}/, tests in {}/, remappings from foundry.toml, remappings.txt and {}", f.src, f.test, f.libs.join(", "));
    } else {
        write(&dir, "foundry.toml", FOUNDRY_TOML, force, &mut made, &mut kept)?;
        write(&dir, ".gitignore", GITIGNORE, force, &mut made, &mut kept)?;
        write(&dir, "src/Counter.sol", COUNTER_SOL, force, &mut made, &mut kept)?;
        write(&dir, "src/Counter.scenario", COUNTER_SCENARIO, force, &mut made, &mut kept)?;
        write(&dir, "test/Counter.t.sol", COUNTER_T_SOL, force, &mut made, &mut kept)?;
        first_contract = Some("src/Counter.sol".into());
        ui::header(&format!("new hyperdrive project in {}", ui::tilde(&dir.canonicalize()?)));
    }
    for m in &made {
        ui::row("created", m, "");
    }
    for k in &kept {
        ui::row("kept", k, "already there (--force overwrites)");
    }
    eprintln!();
    eprintln!("next:");
    let mut steps: Vec<(String, &str)> = Vec::new();
    if dir != Path::new(".") {
        steps.push((format!("cd {}", dir.display()), ""));
    }
    if let Some(c) = &first_contract {
        steps.push((format!("hyperdrive check {c}"), "what changes on Starknet, line by line"));
    }
    steps.push(("hyperdrive test".into(), "Foundry tests and scenarios, on Cairo"));
    if let Some(c) = &first_contract {
        steps.push((format!("hyperdrive build {c}"), "Sierra and CASM in out/"));
    }
    if !foundry {
        steps.push(("hyperdrive run src/Counter.sol \"increment()\" \"number()\"".into(), "deploy locally and call"));
    }
    let width = steps.iter().filter(|(_, w)| !w.is_empty()).map(|(c, _)| c.len()).max().unwrap_or(0);
    for (cmd, what) in &steps {
        if what.is_empty() {
            eprintln!("  {cmd}");
        } else {
            eprintln!("  {cmd:width$}   {what}");
        }
    }
    if !foundry {
        eprintln!();
        ui::hint("test/Counter.t.sol uses hyperdrive's built-in forge-std; `forge install foundry-rs/forge-std` lets forge run it too");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scaffold_then_keep() {
        let dir = std::env::temp_dir().join(format!("hd-init-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        run(Some(&dir), false).unwrap();
        for f in ["hyperdrive.toml", "foundry.toml", ".gitignore", "src/Counter.sol", "src/Counter.scenario", "test/Counter.t.sol"] {
            assert!(dir.join(f).exists(), "{f}");
        }
        // The config parses.
        let (cfg, path) = hd_check::Config::discover(&dir.join("src/Counter.sol")).unwrap();
        assert!(path.is_some() && cfg.acknowledge.is_empty());
        // A second run keeps everything (now a Foundry project).
        std::fs::write(dir.join("src/Counter.sol"), "changed").unwrap();
        run(Some(&dir), false).unwrap();
        assert_eq!(std::fs::read_to_string(dir.join("src/Counter.sol")).unwrap(), "changed");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
