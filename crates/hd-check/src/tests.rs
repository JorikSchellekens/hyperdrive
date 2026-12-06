use super::*;

fn compile(file: &str) -> Object {
    compile_named(file, None)
}

fn compile_named(file: &str, name: Option<&str>) -> Object {
    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION)
        .unwrap()
        .expect("solc not installed: run `hyperdrive doctor` once");
    let path = format!("{}/../../examples/{file}", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(path).unwrap();
    let out = solc.compile(&[(file.to_string(), src)]).unwrap();
    assert!(!out.has_errors(), "{:?}", out.errors);
    let c = out.contracts.iter().rev().find(|c| !c.bytecode.is_empty() && name.is_none_or(|n| c.name == n)).unwrap();
    hd_yul::parse_object(&c.ir_optimized).unwrap()
}

fn codes(r: &Report) -> Vec<&'static str> {
    let mut v: Vec<_> = r.findings.iter().map(|f| f.code.code).collect();
    v.sort();
    v.dedup();
    v
}

#[test]
fn counter_is_clean() {
    let r = check(&compile("Counter.sol"), &Config::default());
    assert!(r.is_clean(), "{:#?}", r.findings);
    // Only msg.sender and the event are environment-dependent.
    assert_eq!(codes(&r), ["HD0101", "HD0130"]);
    assert!(r.exact_ops > 50);
}

#[test]
fn vault_finds_every_difference() {
    let r = check(&compile("Vault.sol"), &Config::default());
    let c = codes(&r);
    for want in ["HD0101", "HD0102", "HD0121", "HD0130", "HD0143", "HD0151", "HD0160", "HD0161", "HD0172"] {
        assert!(c.contains(&want), "missing {want} in {c:?}");
    }
    assert!(!r.is_clean());
}

#[test]
fn acknowledging_clears_divergence() {
    let obj = compile("Vault.sol");
    let mut cfg = Config::default();
    for code in ["HD0143", "HD0151"] {
        cfg.acknowledge.insert(code.into(), "test".into());
    }
    // The hard-coded address still has no link.
    assert!(!check(&obj, &cfg).is_clean());
    cfg.links.insert(
        "WETH".into(),
        config::Link { evm: "0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2".into(), native: None, adapter: None, translate: Some("WETH9".into()) },
    );
    let r = check(&obj, &cfg);
    assert!(r.is_clean(), "{:#?}", r.blocking().collect::<Vec<_>>());
    assert!(r.findings.iter().any(|f| f.code.code == "HD0170" && f.link.as_deref() == Some("WETH")));
}

/// Precompiles are exact, including P256VERIFY at 0x100.
#[test]
fn precompiles() {
    let r = check(&compile("Crypto.sol"), &Config::default());
    assert!(r.is_clean(), "{:#?}", r.findings);
    let c = codes(&r);
    for no in ["HD0160", "HD0161", "HD0168"] {
        assert!(!c.contains(&no), "unexpected {no} in {c:?}");
    }

    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION).unwrap().unwrap();
    let src = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.24;\n\
               contract R { function h(bytes memory d) external view returns (bytes memory o) { assembly { pop(staticcall(gas(), 0x100, add(d, 32), mload(d), 0, 0)) } o = d; } }";
    let out = solc.compile(&[("R.sol".to_string(), src.to_string())]).unwrap();
    let c = out.contracts.iter().find(|c| c.name == "R").unwrap();
    let r = check(&hd_yul::parse_object(&c.ir_optimized).unwrap(), &Config::default());
    assert!(!codes(&r).contains(&"HD0168"), "{:?}", codes(&r));
    assert!(r.is_clean(), "{:#?}", r.findings);
}

/// create2 is mapped (EVM addresses kept), not blocked.
#[test]
fn create2_is_mapped() {
    let r = check(&compile_named("Clones.sol", Some("Deployer")), &Config::default());
    assert!(codes(&r).contains(&"HD0166"), "{:?}", codes(&r));
    assert!(r.is_clean(), "{:#?}", r.findings);
}

fn compile_src(name: &str, src: &str) -> Object {
    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION).unwrap().unwrap();
    let out = solc.compile(&[(format!("{name}.sol"), src.to_string())]).unwrap();
    assert!(!out.has_errors(), "{:?}", out.errors);
    let c = out.contracts.iter().find(|c| c.name == name).unwrap();
    hd_yul::parse_object(&c.ir_optimized).unwrap()
}

/// HD0104: a contract that recovers Ethereum signers and reads msg.sender
/// gets a note at the ecrecover line when claims are off (the default).
#[test]
fn claims_off_note_at_ecrecover() {
    let src = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.24;\n\
               contract S { mapping(address => uint256) public n;\n\
               function use_(bytes32 h, uint8 v, bytes32 r, bytes32 s) external { require(ecrecover(h, v, r, s) == msg.sender); n[msg.sender] += 1; } }";
    let o = compile_src("S", src);
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0104"), "{:?}", codes(&r));
    let f = r.findings.iter().find(|f| f.code.code == "HD0104").unwrap();
    assert!(f.src().is_some(), "HD0104 points at the Solidity line");
    assert!(r.is_clean(), "an info note does not block");
    let mut eth = Config::default();
    eth.addresses.ethereum_accounts = true;
    assert!(!codes(&check(&o, &eth)).contains(&"HD0104"));
    // ecrecover without msg.sender: nothing to say.
    let r = check(&compile("Crypto.sol"), &Config::default());
    assert!(!codes(&r).contains(&"HD0104"), "{:?}", codes(&r));
}
