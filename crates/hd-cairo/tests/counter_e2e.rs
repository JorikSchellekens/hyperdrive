//! Solidity -> Yul -> Cairo -> Cairo VM, end to end.

use hd_cairo::{Chain, Outcome, Project, compile, toolchain};
use starknet_types_core::felt::Felt;

fn sel(sig: &str) -> Vec<u8> {
    use sha3::{Digest, Keccak256};
    Keccak256::digest(sig.as_bytes())[..4].to_vec()
}

fn word(v: u64) -> Vec<u8> {
    let mut w = vec![0u8; 32];
    w[24..].copy_from_slice(&v.to_be_bytes());
    w
}

#[test]
fn counter_end_to_end() {
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION).unwrap().expect("run `hyperdrive doctor` first");
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/Counter.sol")).unwrap();
    let out = solc.compile(&[("Counter.sol".into(), src)]).unwrap();
    let c = out.contracts.iter().find(|c| c.name == "Counter").unwrap();
    let yul = hd_yul::parse_object(&c.ir_optimized).unwrap();
    let lowered = hd_lower::lower_contract("Counter", &yul, &Default::default()).unwrap();

    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd-counter-e2e-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_out".into(), files: hd_lower::project_files(&[lowered], true, false, 1, false) }.write(&dir).unwrap();
    let compiled = compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(&dir);

    let mut chain = Chain::new(compiled).unwrap();
    let alice = Felt::from(0xA11CEu64);
    let (addr, events) = chain.deploy(0, alice, 1, &word(5)).unwrap().expect("deploys");
    assert!(events.is_empty());

    let r = chain.call(alice, addr, &sel("increment()"), [0; 32]).unwrap();
    assert_eq!(r.outcome, Outcome::Success(word(6)), "{r:?}");
    assert_eq!(r.events.len(), 1);

    let mut cd = sel("add(uint256)");
    cd.extend(word(10));
    assert_eq!(chain.call(alice, addr, &cd, [0; 32]).unwrap().outcome, Outcome::Success(word(16)));

    // Overflow reverts with Panic(0x11).
    let mut cd = sel("add(uint256)");
    cd.extend(vec![0xff; 32]);
    let r = chain.call(alice, addr, &cd, [0; 32]).unwrap();
    let mut panic = sel("Panic(uint256)");
    panic.extend(word(0x11));
    assert_eq!(r.outcome, Outcome::Revert(panic));

    // Only the owner can reset.
    let bob = Felt::from(0xB0Bu64);
    let r = chain.call(bob, addr, &sel("reset()"), [0; 32]).unwrap();
    assert!(matches!(r.outcome, Outcome::Revert(_)), "{r:?}");
    assert_eq!(chain.call(alice, addr, &sel("reset()"), [0; 32]).unwrap().outcome, Outcome::Success(vec![]));
    assert_eq!(chain.call(alice, addr, &sel("count()"), [0; 32]).unwrap().outcome, Outcome::Success(word(0)));

    // `__evm_delegatecall` is only for delegatecalls armed in the executing
    // storage: called directly (e.g. to forge msg.value) it is refused.
    let enc = hd_cairo::run::encode_bytes(&sel("count()"));
    let mut calldata = vec![Felt::from(enc.len() as u64)];
    calldata.extend(enc);
    let err = chain.invoke(alice, addr, "__evm_delegatecall", &calldata).unwrap_err();
    assert!(format!("{err:#}").contains("not a delegatecall"), "{err:#}");
}
