//! Every example scenario must behave identically on Cairo and on the EVM,
//! through the real CLI (`hyperdrive test examples`).

use std::process::Command;

/// `build` splits a class that is under the CASM limit but over a byte
/// limit (here `[split] max_class_bytes`, standing in for Starknet's
/// `max_contract_class_object_size`), every class it writes is under it,
/// and when no split can get there the error names the limit.
#[test]
fn build_splits_until_every_declare_limit_holds() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let dir = std::env::temp_dir().join(format!("hd-declare-limits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(root.join("tests/rt/Outline.sol"), dir.join("Outline.sol")).unwrap();
    let build = |cap: Option<usize>| {
        let toml = cap.map(|c| format!("[split]\nmax_class_bytes = {c}\n")).unwrap_or_default();
        std::fs::write(dir.join("hyperdrive.toml"), toml).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive")).args(["build", "Outline.sol"]).env("NO_COLOR", "1").current_dir(&dir).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let measure = |name: &str| {
        let o = dir.join("out/Outline");
        let s = std::fs::read_to_string(o.join(format!("{name}.contract_class.json"))).unwrap();
        let c = std::fs::read_to_string(o.join(format!("{name}.compiled_contract_class.json"))).unwrap();
        hd_cairo::declare_limits::measure_class(&s, &c, None).unwrap()
    };
    // Unsplit, it fits every published limit.
    let (ok, all) = build(None);
    assert!(ok, "{all}");
    assert!(!dir.join("out/Outline/split.json").exists(), "{all}");
    let whole = measure("Outline");
    assert!(whole.fits(&Default::default()), "{whole:?}");
    // One byte under its Sierra class JSON: split, and every class fits.
    let cap = whole.class_object_bytes - 1;
    let (ok, all) = build(Some(cap));
    assert!(ok, "{all}");
    assert!(all.contains("to fit Starknet's declare limits"), "{all}");
    let plan = std::fs::read_to_string(dir.join("out/Outline/split.json")).unwrap();
    let plan = hd_lower::split::Plan::from_json(&plan).unwrap();
    assert!(plan.is_split(), "{all}");
    let budget = hd_cairo::declare_limits::Budget { max_class_bytes: Some(cap), ..Default::default() };
    for n in std::iter::once("Outline".to_string()).chain(plan.class_names("Outline")) {
        let m = measure(&n);
        assert!(m.class_object_bytes <= cap && m.fits(&budget), "{n}: {m:?}\n{all}");
    }
    // A cap no class can meet: the error names the limit.
    let (ok, all) = build(Some(1_000));
    assert!(!ok, "{all}");
    assert!(all.contains("max_contract_class_object_size"), "{all}");
    let _ = std::fs::remove_dir_all(&dir);
}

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

/// A revert is reported at the Solidity line that reverted, also when the
/// Cairo compiler merged its tail with another revert's.
#[test]
fn revert_points_at_its_own_line() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["run", "tests/rt/RevertSite.sol", "bob: mint(1)", "renounce()"])
        .env("NO_COLOR", "1")
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let after = |call: &str| -> String {
        let mut it = all.lines().skip_while(|l| !l.contains(call));
        it.next();
        it.find(|l| l.contains("-->")).unwrap_or_default().to_string()
    };
    assert!(after("mint(1)").contains("RevertSite.sol:15:"), "{all}");
    assert!(after("renounce()").contains("RevertSite.sol:20:"), "{all}");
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

/// A Solidity vault over a native token (the standard links of
/// registry/native/sepolia.toml, STRK pointed at the runner's value token):
/// frank, an account above 2^160 like every real Starknet account, approves
/// the vault on the token directly, the vault pulls with transferFrom (also
/// through Morpho-style low-level SafeTransferLib checks) and pays back with
/// transfer. Paying an alias with no known Starknet address fails closed.
#[test]
fn native_vault_pulls_from_starknet_account() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args([
            "run",
            "tests/native/NativeVault.sol",
            "deploy NativeVault() as vault",
            "frank: strk.approve(vault, 5000)",
            "frank: vault.deposit(3000)",
            "frank: vault.withdraw(1000)",
            "frank: vault.depositSafe(500)",
            "vault.held()",
            "vault.deposit(1)",
            "frank: vault.withdrawTo(alice, 100)",
            "frank: vault.withdrawTo(0x1234, 1)",
            "frank: vault.balanceOf(frank)",
            "frank: vault.withdraw(2400)",
            "vault.balanceOf(alice)",
        ])
        .env("NO_COLOR", "1")
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    let line = |call: &str| all.lines().find(|l| l.contains(call)).unwrap_or_default().to_string();
    assert!(line("strk.approve(vault, 5000)").contains("(1)"), "{all}");
    for ok in ["deposit(3000)", "withdraw(1000)", "depositSafe(500)", "withdrawTo(alice, 100)", "withdraw(2400)"] {
        assert!(line(ok).ends_with("()"), "{ok}: {all}");
    }
    assert!(line("held()").ends_with("(2500)"), "{all}");
    assert!(line("alice  deposit(1)").contains("reverted"), "no allowance: {all}");
    assert!(line("withdrawTo(0x1234, 1)").contains("hd: unknown account"), "{all}");
    // 100 ether funding, 3000 + 500 in, 1000 + 2400 back, 100 to alice.
    assert!(line("frank  balanceOf(frank)").ends_with("(99999999999999997500)"), "{all}");
    assert!(line("balanceOf(alice)").ends_with("(100000000000000000100)"), "{all}");
}

/// `new Child` whose code offset solc's optimizer bound to a variable
/// (Seaport's ConduitController constructor; hd-lower dataprop.rs): the
/// constructor's CREATE2 and a later one match the EVM. Before the pass the
/// optimized build's constructor failed with 'hd: create of unknown object'.
#[test]
fn child_offset_through_a_variable() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/rt/ChildOffset.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "optimized and unoptimized Yul: {stdout}");
}

/// Seaport 1.6's TLOAD probe (tests/rt/tload): `create(0, 22, 10)` of the
/// raw init code 0x6002601e613d5c3d52f3 deploys the shared class
/// HdTloadProbe at the EVM's CREATE address, and staticcall, call,
/// delegatecall to it and the TSTORE reentrancy guard match revm. Before
/// rt::create::known_init the constructor reverted with 'hd: create of
/// unknown object'.
#[test]
fn seaport_tload_probe() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/rt/tload/TloadProbe.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "optimized and unoptimized Yul: {stdout}");
}

/// EIP-1167 clones (tests/rt/clones): the released OpenZeppelin 5.3.0 and
/// 4.4.0 Clones and Solady v0.1.27 LibClone create clones (plain, PUSH0,
/// deterministic, with immutable args, a clone of a clone, a clone of an
/// address without code); calls, value, reverts, staticcall, delegatecall,
/// extcodesize/extcodehash/extcodecopy and the args readers match revm.
/// Before rt::create::clone_of every clone creation reverted with
/// 'hd: create of unknown object'.
#[test]
fn eip1167_clones() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/rt/clones/Clones.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "optimized and unoptimized Yul: {stdout}");
}

/// The other minimal proxies, created by the libraries' own unchanged
/// sources (tests/rt/clones/vendor): 0xSplits v2's clone (receive event on
/// empty calldata, also static and delegated), wighawag
/// ClonesWithImmutableArgs, EIP-3448 MetaProxyDeployer, the ERC-6551
/// registry's account proxy and Solady's ERC-1967 proxy (upgrade through
/// the slot, deterministic, predicted, colliding, with value). Calls,
/// events, reverts and storage match revm.
#[test]
fn minimal_proxies() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/rt/clones/Proxies.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "optimized and unoptimized Yul: {stdout}");
}

/// Creation from stored creation code (tests/rt/splitcode), as Balancer
/// v2's and Pendle v2's BaseSplitCodeFactory do it: CodeDeployer code-data
/// contracts (HdClone kind 2) hold the two halves of Pool's creation code,
/// a factory reads them back with extcodecopy, appends constructor
/// arguments and creates Pool with create and create2 (a reverting
/// constructor, value, a taken create2 address, the predicted address);
/// extcodesize/extcodehash/extcodecopy and a call of code data match revm.
/// Before rt::create::stored_of every such creation reverted with
/// 'hd: create of unknown object'.
#[test]
fn split_code_factories() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "tests/rt/splitcode/SplitCode.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "optimized and unoptimized Yul: {stdout}");
}

/// `diff` renames a keccak256 slot to its Poseidon slot only in the
/// contract that computed the Poseidon slot: a contract built with keccak256
/// slots (HD0124) holding an entry at the same EVM slot is compared at that
/// slot. (Before the slot map was per contract, KeccakSlots' entry was read
/// at PoseidonSlots' Poseidon slot and reported as a mismatch.)
#[test]
fn slot_map_is_per_contract() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["diff", "tests/rt/SlotMapPerContract.sol", "deploy PoseidonSlots() as p", "deploy KeccakSlots() as k", "p.set(5)", "k.set(7)", "k.raw(alice)"])
        .env("NO_COLOR", "1")
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    assert!(all.contains("2 storage slots compared, 0 mismatch(es)"), "{all}");
}

/// HyperGovernor, GovTimelock and TokenStreams (registry/governance) against
/// the EVM: three proposals through propose, vote, queue and execute, with
/// `warp`. Slow (about 8 minutes, 3.3 GB peak):
///
///     cargo test -p hyperdrive --test scenarios governance_matches_evm -- --ignored
#[test]
#[ignore = "slow: compiles and runs an OpenZeppelin Governor, timelock and streams"]
fn governance_matches_evm() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["test", "registry/governance/Governance.scenario"])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stdout}\n{stderr}");
    assert_eq!(stdout.matches("pass ").count(), 2, "{stdout}");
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

/// Code with Poseidon storage slots and code with keccak256 slots never
/// share storage (HD0123, A-SLOT-MODE): after a slot-mode neutral proxy has
/// run a Poseidon-slot implementation, an upgrade to a keccak-slot one
/// reverts in its delegatecall frame instead of reading another layout.
/// Starknet deliberately differs from the EVM here, so this runs without `diff`.
#[test]
fn slot_mode_marker_refuses_mixed_storage() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args([
            "run",
            "tests/rt/SlotModeClash.sol",
            "deploy PoseidonImpl() as p",
            "deploy KeccakImpl() as k",
            "deploy ClashProxy(p) as proxy",
            "proxy.bump()",
            "proxy.bump()",
            "proxy.upgradeTo(k)",
            "proxy.bump()",
            "k.bump()",
        ])
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    let lines: Vec<&str> = all.lines().filter(|l| l.contains("bump()")).collect();
    assert_eq!(lines.len(), 4, "{all}");
    assert!(lines[0].trim_end().ends_with("(1)") && lines[1].trim_end().ends_with("(2)"), "{all}");
    assert!(lines[2].contains("reverted") && lines[2].contains("hyperdrive: storage slot mode mismatch"), "{all}");
    assert!(lines[3].trim_end().ends_with("(1)"), "{all}");
}

/// Outlined functions (SPEC "Outlining inside a function", A-OUTLINE-RT): with
/// a split plan that runs four internal functions in two outline classes,
/// every call behaves on Cairo as on revm: memory crossing both ways,
/// storage, events, call value and calldata inside, returndata of a call
/// made inside, and `return`, `stop`, custom errors, `require` and
/// `invalid` inside the outlined function.
#[test]
fn outlined_functions_match_evm() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let dir = std::env::temp_dir().join(format!("hd-outline-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("out/Outline")).unwrap();
    std::fs::copy(root.join("tests/rt/Outline.sol"), dir.join("Outline.sol")).unwrap();
    let sel = |s: &str| format!("\"{:#010x}\"", u32::from_be_bytes(alloy_primitives::keccak256(s.as_bytes())[..4].try_into().unwrap()));
    let part: Vec<String> =
        ["again(uint256,uint256)", "call(uint256)", "memory_(uint256,uint256)", "world(uint256,bytes)", "halt(uint256)"].iter().map(|s| sel(s)).collect();
    let plan = format!(
        "{{\n  \"ctor\": false,\n  \"parts\": [[{}]],\n  \"outline\": [[\"fun_oCall\", \"fun_oHalt\"], [\"fun_oMemory\", \"fun_oWorld\"]],\n  \"hashes\": []\n}}\n",
        part.join(", ")
    );
    std::fs::write(dir.join("out/Outline/split.json"), plan).unwrap();
    let calls = [
        "memory_(3, 5)",
        "memory_(1, 0)",
        "world{value: 7}(4, 0x0102030405)",
        "world(4, 0x)",
        "call(9)",
        "halt(0)",
        "halt(1)",
        "halt(2)",
        "halt(3)",
        "halt(4)",
        "halt(5)",
        "again{value: 3}(6, 0)",
        "again(5, 1)",
        "again(5, 3)",
        "total()",
        "slots(4)",
        "slots(6)",
    ];
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .arg("diff")
        .arg("Outline.sol")
        .args(calls)
        .env("NO_COLOR", "1")
        .current_dir(&dir)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    // The plan was used: the part class calls the outline classes.
    let src: String = std::fs::read_dir(dir.join("out/Outline/cairo/src"))
        .unwrap()
        .flatten()
        .filter_map(|e| std::fs::read_to_string(e.path()).ok())
        .collect();
    assert!(src.contains("rt::outline::call(ref ctx, super::outline_class(2)"), "no outlined call in the Cairo source\n{all}");
    assert!(src.contains("pub mod Outline_O2"), "no outline class in the Cairo source\n{all}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Value to an address with no known Starknet account fails and moves
/// nothing (HD0112): frank's account is above 2^160, so a contract sees
/// only its low 160 bits, and paying that number would lose the value.
/// Before the fix `forward` succeeded and alice's ether vanished. frank
/// himself (the transaction's account), dave (deployed at his number) and
/// contracts are still paid. No revm twin: the EVM would pay every address.
#[test]
fn value_to_unknown_account_fails() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let run = |file: &str, steps: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
            .arg("run")
            .arg(file)
            .args(steps)
            .env("NO_COLOR", "1")
            .current_dir(root)
            .output()
            .expect("running hyperdrive");
        let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{all}");
        all
    };
    let all = run(
        "examples/Piggy.sol",
        &[
            "deploy Piggy() as piggy",
            "piggy.forward{value: 1 ether}(frank)",
            "piggy.forward{value: 1 ether}(erin)",
            "piggy.forward{value: 1 ether}(0x0000000000000000000000000000000000c0ffee)",
            "piggy.balanceOf(alice)",
            "frank: piggy.forward{value: 2 ether}(frank)",
            "frank: piggy.balanceOf(frank)",
            "piggy.forward{value: 3 ether}(dave)",
            "piggy.balanceOf(dave)",
            "piggy.total()",
        ],
    );
    let line = |call: &str| all.lines().find(|l| l.contains(call)).unwrap_or_default().to_string();
    assert!(line("alice  forward{value: 1 ether}(frank)").contains("reverted"), "{all}");
    assert!(line("forward{value: 1 ether}(erin)").contains("reverted"), "{all}");
    assert!(line("forward{value: 1 ether}(0x").contains("reverted"), "{all}");
    assert!(line("balanceOf(alice)").ends_with("(100000000000000000000)"), "{all}");
    assert!(line("frank  forward{value: 2 ether}(frank)").ends_with("()"), "{all}");
    assert!(line("balanceOf(frank)").ends_with("(100000000000000000000)"), "{all}");
    assert!(line("balanceOf(dave)").ends_with("(103000000000000000000)"), "{all}");
    assert!(line("total()").ends_with("(0)"), "{all}");

    let all = run("examples/Jar.sol", &["deploy Jar() as jar", "deposit{value: 3 ether}()", "smash(frank)", "smash(dave)"]);
    let line = |call: &str| all.lines().find(|l| l.contains(call)).unwrap_or_default().to_string();
    assert!(line("smash(frank)").contains("hd: unknown beneficiary"), "{all}");
    assert!(line("smash(dave)").ends_with("()"), "{all}");
}

/// An account that registered its low 160 bits (HdRegistry
/// `register_account`) is paid by contracts whoever sends the transaction:
/// call with value and selfdestruct. Registering twice is a no-op.
#[test]
fn registered_account_receives_value() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args([
            "run",
            "examples/Piggy.sol",
            "deploy Piggy() as piggy",
            "piggy.forward{value: 1 ether}(frank)",
            "register frank",
            "register frank",
            "piggy.forward{value: 2 ether}(frank)",
            "frank: piggy.balanceOf(frank)",
            "piggy.balanceOf(alice)",
        ])
        .env("NO_COLOR", "1")
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    let lines = |call: &str| all.lines().filter(|l| l.contains(call)).map(str::to_string).collect::<Vec<_>>();
    assert!(lines("forward{value: 1 ether}(frank)")[0].contains("reverted"), "{all}");
    let reg = lines("register_account()");
    assert_eq!(reg.len(), 2, "{all}");
    assert!(reg.iter().all(|l| l.ends_with("registered")), "{all}");
    assert!(lines("forward{value: 2 ether}(frank)")[0].ends_with("()"), "{all}");
    assert!(lines("balanceOf(frank)")[0].ends_with("(102000000000000000000)"), "{all}");
    assert!(lines("balanceOf(alice)")[0].ends_with("(98000000000000000000)"), "{all}");

    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(["run", "examples/Jar.sol", "deploy Jar() as jar", "deposit{value: 3 ether}()", "register frank", "smash(frank)"])
        .env("NO_COLOR", "1")
        .current_dir(root)
        .output()
        .expect("running hyperdrive");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{all}");
    assert!(all.lines().any(|l| l.contains("smash(frank)") && l.ends_with("()")), "{all}");
}
