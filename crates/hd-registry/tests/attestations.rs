//! HdAttestations on the local runner (hd-cairo Chain): every entry point,
//! the owner checks, the indexes and the events.

use hd_cairo::{Chain, Project, toolchain};
use hd_registry::attest::{self, Attestation, Claim, Kind};
use starknet_types_core::felt::Felt;

fn chain() -> Chain {
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let lowered = vec![hd_lower::Lowered {
        name: "HdAttestations".into(),
        module: "attestations".into(),
        source: attest::SOURCE.into(),
        ctor_abi: Vec::new(),
        entries: Vec::new(),
        skipped: Vec::new(),
    }];
    let dir = std::env::temp_dir().join(format!("hd-attest-test-{}", std::process::id()));
    // Address mode 1 (the default): the attestation contract does not use rt::alias.
    Project { name: "hd_out".into(), files: hd_lower::project_files(&lowered, true, false, 1, false) }.write(&dir).unwrap();
    let compiled = hd_cairo::compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(&dir);
    Chain::new(compiled).unwrap()
}

#[test]
fn compiles_as_a_class() {
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let p = Project { name: "hd_attest".into(), files: attest::project_files() };
    let arts = hd_cairo::contract_classes(&p, &corelib, &[attest::CONTRACT_PATH.to_string()]).unwrap_or_else(|e| panic!("{e}"));
    assert!(arts[0].0.casm_len > 0);
}

const OWNER: u64 = 0x0A;
const ALICE: u64 = 0xA11CE;
const BOB: u64 = 0xB0B;

fn claim(eth: u8, sn: u64) -> Claim {
    Claim {
        chain_id: 1,
        eth_address: [eth; 20],
        code_hash: [eth; 32],
        starknet_address: Felt::from(sn),
        main_class: Felt::from(0xC1A55u64),
        classes_hash: attest::classes_hash(&[Felt::from(0xC1A55u64)]),
        hyperdrive_version: "0.1.0".into(),
        hyperdrive_commit: "e38259a".into(),
        config_hash: Felt::from(0xC0FFEEu64),
        kind: Kind::Rebuild,
    }
}

fn get(c: &mut Chain, at: Felt, id: u64) -> Attestation {
    let out = c.invoke(Felt::from(ALICE), at, "get", &[Felt::from(id)]).unwrap();
    Attestation::from_felts(id, &out).unwrap()
}

fn ids(c: &mut Chain, at: Felt, entry: &str, args: &[Felt]) -> Vec<u64> {
    attest::ids(&c.invoke(Felt::from(ALICE), at, entry, args).unwrap()).unwrap()
}

#[test]
fn attestation_registry() {
    let mut c = chain();
    let class = c.classes[0];
    // Zero owner is refused.
    assert!(c.deploy_raw(class, Felt::ONE, 1, &[Felt::ZERO]).is_err());
    let at = c.deploy_raw(class, Felt::ONE, 2, &[Felt::from(OWNER)]).unwrap();
    assert_eq!(c.invoke(Felt::from(BOB), at, "owner", &[]).unwrap(), vec![Felt::from(OWNER)]);
    assert_eq!(c.invoke(Felt::from(BOB), at, "count", &[]).unwrap(), vec![Felt::ZERO]);

    // Anyone attests; ids count from 1; the record holds attester and time.
    let a = claim(0x11, 0x5A);
    let out = c.invoke(Felt::from(ALICE), at, "attest", &a.to_felts().unwrap()).unwrap();
    assert_eq!(out, vec![Felt::ONE]);
    let ev = c.drain_events(at).unwrap();
    assert_eq!(ev.len(), 1, "one Attested event");
    assert_eq!(ev[0].keys[0], hd_cairo::selector("Attested"));
    assert_eq!(ev[0].keys[1], Felt::ONE, "id is a key");
    let r = get(&mut c, at, 1);
    assert_eq!(r.claim, a);
    assert_eq!(r.attester, Felt::from(ALICE));
    assert_eq!(r.timestamp, c.timestamp);
    assert!(!r.featured && !r.revoked);

    // A second attester for the same contract, and a class-only claim (no Starknet address).
    let b = claim(0x11, 0x5A);
    assert_eq!(c.invoke(Felt::from(BOB), at, "attest", &b.to_felts().unwrap()).unwrap(), vec![Felt::from(2u64)]);
    let d = claim(0x22, 0);
    assert_eq!(c.invoke(Felt::from(BOB), at, "attest", &d.to_felts().unwrap()).unwrap(), vec![Felt::from(3u64)]);
    c.drain_events(at).unwrap();
    assert_eq!(c.invoke(Felt::from(BOB), at, "count", &[]).unwrap(), vec![Felt::from(3u64)]);
    let eth = |x: u8| Felt::from_bytes_be_slice(&[x; 20]);
    assert_eq!(ids(&mut c, at, "by_ethereum", &[Felt::ONE, eth(0x11)]), vec![1, 2]);
    assert_eq!(ids(&mut c, at, "by_ethereum", &[Felt::ONE, eth(0x22)]), vec![3]);
    assert_eq!(ids(&mut c, at, "by_ethereum", &[Felt::from(10u64), eth(0x11)]), Vec::<u64>::new(), "other chain");
    assert_eq!(ids(&mut c, at, "by_starknet", &[Felt::from(0x5Au64)]), vec![1, 2]);
    assert_eq!(ids(&mut c, at, "by_starknet", &[Felt::ZERO]), Vec::<u64>::new(), "class-only claims are not indexed under 0");

    // Bad claims.
    let mut bad = claim(0x33, 1).to_felts().unwrap();
    bad[10] = Felt::from(2u64);
    assert!(c.invoke(Felt::from(ALICE), at, "attest", &bad).unwrap_err().to_string().contains("att: unknown kind"));
    let mut bad = claim(0x33, 1).to_felts().unwrap();
    bad[1] = Felt::from_hex("0x10000000000000000000000000000000000000000").unwrap();
    assert!(c.invoke(Felt::from(ALICE), at, "attest", &bad).unwrap_err().to_string().contains("160 bits"));
    let mut bad = claim(0x33, 1).to_felts().unwrap();
    bad[1] = Felt::ZERO;
    assert!(c.invoke(Felt::from(ALICE), at, "attest", &bad).is_err());
    let mut bad = claim(0x33, 1).to_felts().unwrap();
    bad[5] = Felt::ZERO;
    assert!(c.invoke(Felt::from(ALICE), at, "attest", &bad).unwrap_err().to_string().contains("att: zero class"));
    assert!(c.invoke(Felt::from(ALICE), at, "get", &[Felt::from(4u64)]).unwrap_err().to_string().contains("no such attestation"));
    assert!(c.invoke(Felt::from(ALICE), at, "get", &[Felt::ZERO]).is_err());

    // Curation is the owner's.
    assert!(c.invoke(Felt::from(ALICE), at, "set_featured", &[Felt::ONE, Felt::ONE]).unwrap_err().to_string().contains("att: not owner"));
    assert!(c.invoke(Felt::from(ALICE), at, "set_revoked", &[Felt::ONE, Felt::ONE, Felt::ZERO]).is_err());
    assert!(c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::from(9u64), Felt::ONE]).is_err(), "unknown id");
    c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::from(3u64), Felt::ONE]).unwrap();
    c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::ONE, Felt::ONE]).unwrap();
    assert_eq!(ids(&mut c, at, "featured", &[]), vec![3, 1]);
    c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::from(3u64), Felt::ZERO]).unwrap();
    assert_eq!(ids(&mut c, at, "featured", &[]), vec![1]);
    c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::from(3u64), Felt::ONE]).unwrap();
    assert_eq!(ids(&mut c, at, "featured", &[]), vec![3, 1], "featured again keeps its first place, listed once");
    let ev = c.drain_events(at).unwrap();
    assert_eq!(ev.len(), 4);
    assert!(ev.iter().all(|e| e.keys[0] == hd_cairo::selector("Featured")));
    assert!(get(&mut c, at, 3).featured);

    let reason = attest::short_string("wrong address").unwrap();
    c.invoke(Felt::from(OWNER), at, "set_revoked", &[Felt::from(2u64), Felt::ONE, reason]).unwrap();
    let ev = c.drain_events(at).unwrap();
    assert_eq!(ev.len(), 1);
    assert_eq!(ev[0].keys[0], hd_cairo::selector("Revoked"));
    assert_eq!(ev[0].data, vec![Felt::ONE, reason]);
    let r = get(&mut c, at, 2);
    assert!(r.revoked);
    assert_eq!(r.claim, b, "revoking keeps the record");
    c.invoke(Felt::from(OWNER), at, "set_revoked", &[Felt::from(2u64), Felt::ZERO, Felt::ZERO]).unwrap();
    assert!(!get(&mut c, at, 2).revoked);
    c.drain_events(at).unwrap();

    // Ownership moves; the old owner loses curation.
    assert!(c.invoke(Felt::from(ALICE), at, "transfer_ownership", &[Felt::from(ALICE)]).is_err());
    assert!(c.invoke(Felt::from(OWNER), at, "transfer_ownership", &[Felt::ZERO]).is_err());
    c.invoke(Felt::from(OWNER), at, "transfer_ownership", &[Felt::from(BOB)]).unwrap();
    let ev = c.drain_events(at).unwrap();
    assert_eq!(ev[0].keys[0], hd_cairo::selector("OwnershipTransferred"));
    assert_eq!(ev[0].data, vec![Felt::from(OWNER), Felt::from(BOB)]);
    assert_eq!(c.invoke(Felt::from(BOB), at, "owner", &[]).unwrap(), vec![Felt::from(BOB)]);
    assert!(c.invoke(Felt::from(OWNER), at, "set_featured", &[Felt::ONE, Felt::ZERO]).is_err());
    c.invoke(Felt::from(BOB), at, "set_featured", &[Felt::ONE, Felt::ZERO]).unwrap();
    assert_eq!(ids(&mut c, at, "featured", &[]), vec![3]);
}
