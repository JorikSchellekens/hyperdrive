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
    for code in ["HD0143", "HD0151", "HD0161"] {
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

/// ecrecover, sha256 and identity are exact; other precompiles are blocked.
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
               contract R { function h(bytes memory d) external view returns (bytes memory o) { assembly { pop(staticcall(gas(), 8, add(d, 32), mload(d), 0, 0)) } o = d; } }";
    let out = solc.compile(&[("R.sol".to_string(), src.to_string())]).unwrap();
    let c = out.contracts.iter().find(|c| c.name == "R").unwrap();
    let r = check(&hd_yul::parse_object(&c.ir_optimized).unwrap(), &Config::default());
    assert!(codes(&r).contains(&"HD0168"), "{:?}", codes(&r));
    assert!(!r.is_clean());
}

/// create2 is mapped (EVM addresses kept), not blocked.
#[test]
fn create2_is_mapped() {
    let r = check(&compile_named("Clones.sol", Some("Deployer")), &Config::default());
    assert!(codes(&r).contains(&"HD0166"), "{:?}", codes(&r));
    assert!(r.is_clean(), "{:#?}", r.findings);
}
