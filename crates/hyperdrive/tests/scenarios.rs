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
