//! Foundry tests on Cairo, through the real CLI: cheatcodes work, failures
//! carry forge's messages, and the exit code says whether tests failed.

use std::process::Command;

#[test]
fn cheatcodes_and_failure_reasons() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/forge");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "Cheats.t.sol", "--json", "--fuzz-runs", "3"])
        .current_dir(dir)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // Some tests fail on purpose: exit code 1, "found a problem".
    assert_eq!(out.status.code(), Some(1), "{stdout}\n{stderr}");
    let doc: serde_json::Value = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout}\n{stderr}"));
    let tests = doc["foundry"][0]["tests"].as_array().expect("tests");
    let get = |name: &str| tests.iter().find(|t| t["name"].as_str().is_some_and(|n| n.starts_with(name))).unwrap_or_else(|| panic!("{name}: {stdout}"));
    for t in tests {
        let name = t["name"].as_str().unwrap();
        if !name.starts_with("test_Fails_") {
            assert_eq!(t["status"], "pass", "{t}");
        }
    }
    assert_eq!(get("testFuzz_Bound")["fuzz_runs"], 3);
    let reason = |name: &str| {
        let t = get(name);
        assert_eq!(t["status"], "fail", "{t}");
        t["reason"].as_str().unwrap_or_default().to_string()
    };
    assert_eq!(reason("test_Fails_Eq"), "one: 1 != 2");
    assert_eq!(reason("test_Fails_Revert"), "TooBig(500)");
    assert!(reason("test_Fails_Unsupported").starts_with("unsupported cheatcode vm.etch(address,bytes)"), "{stdout}");
}
