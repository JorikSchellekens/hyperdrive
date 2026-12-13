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

/// solc's extcodesize check before `I(msg.sender).f()` (Morpho Blue's
/// supply callback) is HD0140, not a code-length check on a user (HD0143);
/// `msg.sender.code.length == 0` in the source still is.
#[test]
fn call_guard_on_caller_is_not_an_eoa_check() {
    let solc = hd_solc::find(hd_solc::DEFAULT_VERSION).unwrap().unwrap();
    let src = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.24;\n\
               interface CB { function onSupply(uint256 a, bytes calldata d) external; }\n\
               contract M { uint256 public t;\n\
                 function supply(uint256 a, bytes calldata d) external { t += a; if (d.length > 0) CB(msg.sender).onSupply(a, d); }\n\
                 function eoa() external view returns (bool) { return msg.sender.code.length == 0; } }";
    let out = solc.compile(&[("M.sol".to_string(), src.to_string())]).unwrap();
    assert!(!out.has_errors(), "{:?}", out.errors);
    let c = out.contracts.iter().find(|c| c.name == "M").unwrap();
    let r = check(&hd_yul::parse_object(&c.ir_optimized).unwrap(), &Config::default());
    let lines: Vec<(u32, &str)> = r
        .findings
        .iter()
        .filter(|f| matches!(f.code.code, "HD0140" | "HD0143"))
        .map(|f| (src[..f.loc.src.unwrap().start as usize].lines().count() as u32, f.code.code))
        .collect();
    // Line 5 is the callback, line 6 the code-length check.
    assert!(lines.contains(&(5, "HD0140")), "{lines:?}");
    assert!(!lines.contains(&(5, "HD0143")), "{lines:?}");
    assert!(lines.contains(&(6, "HD0143")), "{lines:?}");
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

/// HD0169: an EVM CREATE2 address computation is divergent when contracts
/// are the low 160 bits of their Starknet address, and silent otherwise.
#[test]
fn create2_prediction_with_starknet_aliases() {
    let o = compile_named("Clones.sol", Some("Deployer"));
    assert!(!codes(&check(&o, &Config::default())).contains(&"HD0169"));
    let mut c = Config::default();
    c.addresses.contract_aliases = config::ContractAliases::Starknet;
    let r = check(&o, &c);
    assert!(codes(&r).contains(&"HD0169"), "{:?}", codes(&r));
    assert!(!r.is_clean(), "divergent until acknowledged");
    c.acknowledge.insert("HD0169".into(), "predict() is informational".into());
    assert!(check(&o, &c).is_clean());
    // A contract that creates without predicting addresses.
    let r = check(&compile("Factory.sol"), &c);
    assert!(!codes(&r).contains(&"HD0169"), "{:?}", codes(&r));
    // Reading a bytes1 masks with `and(x, shl(248, 255))`: not a preimage.
    let o = compile_src(
        "First",
        "pragma solidity ^0.8.24; contract First { function f(bytes memory b) external pure returns (bytes1) { return b[0]; } }",
    );
    let r = check(&o, &c);
    assert!(!codes(&r).contains(&"HD0169"), "{:?}", codes(&r));
}

/// HD0112: a call with value and selfdestruct get a note (value is paid
/// only to contracts and known accounts); a call without value does not.
#[test]
fn value_recipient_note() {
    let src = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.24;\n\
               contract P { function pay(address payable to) external payable { to.transfer(msg.value); }\n\
               function ping(address to) external { (bool ok, ) = to.call(\"\"); require(ok); }\n\
               function end(address payable to) external { selfdestruct(to); } }";
    let r = check(&compile_src("P", src), &Config::default());
    let n = r.findings.iter().filter(|f| f.code.code == "HD0112").count();
    assert_eq!(n, 2, "{:#?}", r.findings);
    assert!(r.findings.iter().filter(|f| f.code.code == "HD0112").all(|f| f.src().is_some()));
    let q = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.24;\n\
             contract Q { function ping(address to) external { (bool ok, ) = to.call(\"\"); require(ok); } }";
    let r = check(&compile_src("Q", q), &Config::default());
    assert!(!codes(&r).contains(&"HD0112"), "{:?}", codes(&r));
}

/// HD0165. Seaport's ConduitController pattern (tests/rt/ChildOffset.sol):
/// solc binds `dataoffset("Leaf")` to a variable that both copies of the
/// child's code read. check follows it as the lowering does (hd-lower
/// dataprop.rs): the creation is mapped (HD0166) and nothing is blocked.
#[test]
fn child_offset_through_a_variable() {
    let src = std::fs::read_to_string(format!("{}/../../tests/rt/ChildOffset.sol", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let o = compile_src("ChildOffset", &src);
    // The Yul really has the let-bound form this test is about.
    let yul = hd_yul::print_block(&o.code);
    let bound = yul.lines().find_map(|l| l.trim().strip_prefix("let ").and_then(|r| r.split_once(" := dataoffset(\"Leaf_")).map(|(v, _)| v.to_string()));
    let v = bound.unwrap_or_else(|| panic!("no let-bound dataoffset(\"Leaf_..\") in\n{yul}"));
    assert!(yul.matches(&format!(", {v}, ")).count() >= 2, "both copies read `{v}`:\n{yul}");
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0166"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0165"), "{:?}", codes(&r));
    assert!(r.is_clean(), "{:#?}", r.findings);
}

/// HD0165: a child's offset that reaches `datacopy` other than through a
/// never-assigned variable (here a function argument) is a creation the
/// lowering cannot resolve, so check blocks it instead of passing it.
#[test]
fn unresolved_child_copy_is_blocked() {
    let o = hd_yul::parse_object(
        "object \"A\" { code { function f(off) { datacopy(0, off, datasize(\"B_1\")) sstore(0, create(0, 0, datasize(\"B_1\"))) } f(dataoffset(\"B_1\")) } object \"B_1\" { code { } } object \"A_deployed\" { code { } } }",
    )
    .unwrap();
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0165"), "{:?}", codes(&r));
    assert!(!r.is_clean());
}

/// HD0174: Seaport 1.6's TLOAD probe (tests/rt/tload/TloadProbe.sol, the
/// ReentrancyGuard sequence): `mstore(0, 0x6002601e613d5c3d52f3)` then
/// `create(0, 22, 10)`, in the constructor and in a function. Both creates
/// are the known payload (mapped), none is blocked. They come from one
/// Solidity assembly block, so check reports one finding for both.
#[test]
fn tload_probe_is_known_init_code() {
    let src = std::fs::read_to_string(format!("{}/../../tests/rt/tload/TloadProbe.sol", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let r = check(&compile_src("TloadProbe", &src), &Config::default());
    let n = r.findings.iter().filter(|f| f.code.code == "HD0174").count();
    assert_eq!(n, 1, "{:#?}", r.findings);
    assert!(!codes(&r).contains(&"HD0173"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0163"), "{:?}", codes(&r));
    assert!(r.findings.iter().all(|f| f.code.tier != Tier::Blocked), "{:#?}", r.findings);
}

/// HD0173: any other raw init code in a contract without child objects is
/// blocked: a different payload, the probe's bytes at another offset or
/// length, init code that is not a literal, and a literal written in
/// another function.
#[test]
fn raw_create_is_blocked() {
    for (what, body) in [
        ("other payload", "mstore(0, 0x6002601e613d5c3d52f4) sstore(0, create(0, 22, 10))"),
        ("other offset", "mstore(0, 0x6002601e613d5c3d52f3) sstore(0, create(0, 21, 10))"),
        ("other length", "mstore(0, 0x6002601e613d5c3d52f3) sstore(0, create(0, 22, 9))"),
        ("calldata", "calldatacopy(0, 0, 10) sstore(0, create2(0, 0, 10, 1))"),
        ("probe in another function", "function f() { mstore(0, 0x6002601e613d5c3d52f3) } f() sstore(0, create(0, 22, 10))"),
    ] {
        let o = hd_yul::parse_object(&format!("object \"A\" {{ code {{ {body} }} object \"A_deployed\" {{ code {{ }} }} }}")).unwrap();
        let r = check(&o, &Config::default());
        assert!(codes(&r).contains(&"HD0173"), "{what}: {:?}", codes(&r));
        assert!(!codes(&r).contains(&"HD0174"), "{what}: {:?}", codes(&r));
        assert!(!r.is_clean(), "{what}");
    }
    let o = hd_yul::parse_object(
        "object \"A\" { code { mstore(0, 0x6002601e613d5c3d52f3) sstore(0, create(0, 22, 10)) } object \"A_deployed\" { code { } } }",
    )
    .unwrap();
    assert!(codes(&check(&o, &Config::default())).contains(&"HD0174"));
    assert!(!codes(&check(&o, &Config::default())).contains(&"HD0173"));
}

/// HD0175: a raw create in a contract holding one of the EIP-1167 runtime
/// tails as a literal (OpenZeppelin Clones' two mstores, Solady's `clone`
/// and `clone_PUSH0` constants) is a clone (mapped, not blocked); the same
/// create without such a literal is still HD0173.
#[test]
fn clone_create_is_mapped() {
    for (what, body) in [
        (
            "oz",
            "let i := calldataload(0) mstore(0, or(shr(0xe8, shl(0x60, i)), 0x3d602d80600a3d3981f3363d3d373d3d3d363d73000000)) mstore(0x20, or(shl(0x78, i), 0x5af43d82803e903d91602b57fd5bf3)) sstore(0, create(0, 0x09, 0x37))",
        ),
        ("solady", "mstore(0x21, 0x5af43d3d93803e602a57fd5bf3) mstore(0x14, calldataload(0)) mstore(0, 0x602c3d8160093d39f33d3d3d3d363d3d37363d73) sstore(0, create2(0, 0x0c, 0x35, 1))"),
        ("push0", "mstore(0x24, 0x5af43d5f5f3e6029573d5ffd5b3d5ff3) mstore(0x14, calldataload(0)) mstore(0, 0x602d5f8160095f39f35f5f365f5f37365f73) sstore(0, create(0, 0x0e, 0x36))"),
    ] {
        let o = hd_yul::parse_object(&format!("object \"A\" {{ code {{ {body} }} object \"A_deployed\" {{ code {{ }} }} }}")).unwrap();
        let r = check(&o, &Config::default());
        assert!(codes(&r).contains(&"HD0175"), "{what}: {:?}", codes(&r));
        assert!(!codes(&r).contains(&"HD0173"), "{what}: {:?}", codes(&r));
    }
    let o = hd_yul::parse_object(
        "object \"A\" { code { mstore(0x24, 0x5af43d5f5f3e6029573d5ffd5b3d5ff4) sstore(0, create(0, 0x0e, 0x36)) } object \"A_deployed\" { code { } } }",
    )
    .unwrap();
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0173"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0175"), "{:?}", codes(&r));
}

/// HD0176: a raw create in a contract holding CodeDeployer's 32-byte init
/// word creates a code-data contract (mapped). HD0177: a raw create in a
/// contract that reads code with extcodecopy is creation from stored
/// creation code, mapped only when hyperdrive.toml names the stored
/// contracts (`[create] stored`); without them it is HD0173.
#[test]
fn split_code_creates() {
    let o = hd_yul::parse_object(
        "object \"A\" { code { mstore(0, 0x602038038060206000396000f3fefefefefefefefefefefefefefefefefefefe) sstore(0, create(0, 0, 0x40)) } object \"A_deployed\" { code { } } }",
    )
    .unwrap();
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0176"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0173"), "{:?}", codes(&r));
    let o = hd_yul::parse_object(
        "object \"A\" { code { let a := calldataload(0) extcodecopy(a, 0, 0, 100) sstore(0, create(0, 0, 0x80)) } object \"A_deployed\" { code { } } }",
    )
    .unwrap();
    let r = check(&o, &Config::default());
    assert!(codes(&r).contains(&"HD0173"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0177"), "{:?}", codes(&r));
    let cfg = Config { create: crate::config::Create { stored: vec!["Pool".into()] }, ..Config::default() };
    let r = check(&o, &cfg);
    assert!(codes(&r).contains(&"HD0177"), "{:?}", codes(&r));
    assert!(!codes(&r).contains(&"HD0173"), "{:?}", codes(&r));
}

/// The tails of the other proxy runtimes (0xSplits v2, ClonesWithImmutableArgs,
/// EIP-3448, Solady ERC-1967) mark a raw create as a clone too.
#[test]
fn proxy_tails_are_mapped() {
    for (what, tail) in [
        ("splits", "0x5af43d3d93803e605757fd5bf3"),
        ("cwia", "0x5af43d3d93803e603557fd5bf3"),
        ("meta", "0x5af43d3d93803e603457fd5bf3"),
        ("erc1967", "0x5af43d6000803e6038573d6000fd5b3d6000f3"),
    ] {
        let o = hd_yul::parse_object(&format!(
            "object \"A\" {{ code {{ mstore(0x40, {tail}) sstore(0, create(0, 0, 0x60)) }} object \"A_deployed\" {{ code {{ }} }} }}"
        ))
        .unwrap();
        let r = check(&o, &Config::default());
        assert!(codes(&r).contains(&"HD0175"), "{what}: {:?}", codes(&r));
        assert!(!codes(&r).contains(&"HD0173"), "{what}: {:?}", codes(&r));
    }
}

/// `codesize()` as the offset of a zero-length call region (Solady's
/// `call(gas(), instance, value, codesize(), 0x00, codesize(), 0x00)`) reads
/// no code; every other use is still blocked.
#[test]
fn codesize_as_empty_region_offset_is_exact() {
    let runtime = |body: &str| {
        let o = hd_yul::parse_object(&format!(
            "object \"A\" {{ code {{ }} object \"A_deployed\" {{ code {{ {body} }} }} }}"
        ))
        .unwrap();
        codes(&check(&o, &Config::default())).into_iter().map(str::to_string).collect::<Vec<_>>()
    };
    for ok in [
        "pop(call(gas(), calldataload(0), callvalue(), codesize(), 0x00, codesize(), 0x00))",
        "pop(staticcall(gas(), calldataload(0), codesize(), 0, codesize(), 0))",
        // Optimized Yul (Coinbase Smart Wallet's Solady): the size is a variable that is always 0.
        "let z := 0 pop(call(gas(), calldataload(0), callvalue(), z, z, codesize(), z))",
    ] {
        let c = runtime(ok);
        assert!(!c.iter().any(|c| c == "HD0180"), "{ok}: {c:?}");
    }
    for bad in [
        "mstore(0, codesize())",
        "pop(call(gas(), calldataload(0), 0, codesize(), 1, 0, 0))",
        "pop(call(gas(), calldataload(0), 0, 0, codesize(), 0, 0))",
        // Not always 0: assigned, declared otherwise too, or a parameter.
        "let z := 0 z := calldataload(0) pop(call(gas(), calldataload(0), 0, codesize(), z, 0, 0))",
        "{ let z := 0 } { let z := 1 pop(call(gas(), calldataload(0), 0, codesize(), z, 0, 0)) }",
        "function f(z) { pop(call(gas(), calldataload(0), 0, codesize(), z, 0, 0)) } f(0)",
    ] {
        let c = runtime(bad);
        assert!(c.iter().any(|c| c == "HD0180"), "{bad}: {c:?}");
    }
}
