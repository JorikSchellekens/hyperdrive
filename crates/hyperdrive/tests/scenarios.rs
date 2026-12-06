//! Every example scenario must behave identically on Cairo and on the EVM,
//! through the real CLI (`hyperdrive test examples`).

use std::process::Command;

#[test]
fn examples_match_evm() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "examples"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "hyperdrive test failed:\n{stdout}\n{stderr}");
    assert!(!stdout.contains("FAIL"), "{stdout}");
}

#[test]
fn check_blocks_unacknowledged_divergence() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["build", "examples/Vault.sol"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(stderr.contains("HD0143"), "{stderr}");
    assert!(stderr.contains("environment check of Vault failed"), "{stderr}");
}

/// A native Cairo contract behind a link and a generated adapter: the
/// Wallet pays from its own balance, so the native token sees the Wallet as
/// caller. Native links have no EVM twin, so this runs without `diff`.
#[test]
fn native_link_through_adapter() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["run", "examples/Wallet.sol", "fund{value: 5}()", "pay(bob, 2)", "holdings()", "balanceOf(bob)", "pay(bob, 10)"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let all = format!("{stdout}{stderr}");
    assert!(out.status.success(), "{all}");
    let line = |call: &str| all.lines().find(|l| l.contains(call)).unwrap_or_default().to_string();
    assert!(line("holdings()").ends_with("(3)"), "{all}");
    assert!(line("balanceOf(bob)").ends_with("(100000000000000000002)"), "{all}");
    assert!(line("pay(bob, 10)").contains("reverted"), "{all}");

    // `diff` refuses clearly instead of reporting mismatches.
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["diff", "examples/Wallet.sol", "holdings()"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no EVM twin"));
}

/// Unmodified OpenZeppelin ERC20, ERC721, ERC4626 and ERC1155 contracts against the EVM. Needs
/// `scripts/fetch-oz.sh` once; skipped (with a note) otherwise.
#[test]
fn openzeppelin_matches_evm() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let oz = std::path::Path::new(root).join("tests/oz/lib/openzeppelin-contracts");
    if !oz.is_dir() {
        eprintln!("skipped: run scripts/fetch-oz.sh to test against OpenZeppelin");
        return;
    }
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/oz"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    // HyperToken, HyperNFT, Vault4626 and Multi, each optimized and unoptimized.
    assert_eq!(stdout.matches("pass ").count(), 8, "{stdout}");
}
