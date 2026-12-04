use super::*;

fn compile(file: &str) -> Object {
    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION)
        .unwrap()
        .expect("solc not installed: run `hyperdrive doctor` once");
    let path = format!("{}/../../examples/{file}", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(path).unwrap();
    let out = solc.compile(&[(file.to_string(), src)]).unwrap();
    assert!(!out.has_errors(), "{:?}", out.errors);
    let c = out.contracts.iter().rev().find(|c| !c.bytecode.is_empty()).unwrap();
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
    for want in ["HD0101", "HD0102", "HD0121", "HD0130", "HD0143", "HD0151", "HD0160", "HD0161", "HD0170"] {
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
    assert!(check(&obj, &cfg).is_clean());
}
