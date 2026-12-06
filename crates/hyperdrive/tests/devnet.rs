//! End to end on a local Starknet devnet: `hyperdrive deploy` sets up the
//! network and deploys Counter and Token, then the test talks to them as an
//! external tool would (starknet-rust, typed entry points, Cairo calldata),
//! and checks results, events and that the declared classes are accepted.
//!
//! Needs `starknet-devnet` (0.12 or later): `$HD_DEVNET`, else
//! `~/.hyperdrive/bin/starknet-devnet`, else on PATH. Slow (it compiles both
//! contracts), so ignored by default:
//!
//!     cargo test -p hyperdrive --test devnet -- --ignored --nocapture

use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

use starknet_rust::accounts::{Account, ExecutionEncoding, SingleOwnerAccount};
use starknet_rust::core::types::contract::SierraClass;
use starknet_rust::core::types::{
    BlockId, BlockTag, Call, ContractClass, ExecutionResult, Felt, FunctionCall, TransactionReceiptWithBlockInfo,
};
use starknet_rust::core::utils::{cairo_short_string_to_felt, get_selector_from_name};
use starknet_rust::providers::jsonrpc::HttpTransport;
use starknet_rust::providers::{JsonRpcClient, Provider, Url};
use starknet_rust::signers::{LocalWallet, SigningKey};

type Client = Arc<JsonRpcClient<HttpTransport>>;

fn root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn devnet_binary() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("HD_DEVNET") {
        return Some(PathBuf::from(p));
    }
    let home = std::env::var("HOME").ok().map(|h| PathBuf::from(h).join(".hyperdrive/bin/starknet-devnet"));
    if let Some(h) = home.filter(|h| h.exists()) {
        return Some(h);
    }
    let out = Command::new("which").arg("starknet-devnet").output().ok()?;
    out.status.success().then(|| PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

struct Devnet(Child);

impl Drop for Devnet {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn free_port() -> u16 {
    std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
}

fn hyperdrive(args: &[&str], state: &std::path::Path) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_hyperdrive"))
        .args(args)
        .env("HD_NETWORKS_FILE", state)
        .current_dir(root())
        .output()
        .expect("running hyperdrive");
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(out.status.success(), "hyperdrive {args:?} failed:\n{stderr}");
    eprintln!("{stderr}");
    stderr
}

fn deployed(contract: &str, rpc: &str) -> Felt {
    let p = root().join(format!("examples/out/{contract}/deployments.json"));
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
    Felt::from_hex(v[rpc]["address"].as_str().unwrap()).unwrap()
}

async fn call(client: &Client, to: Felt, entry: &str, calldata: Vec<Felt>) -> Vec<Felt> {
    let r = FunctionCall { contract_address: to, entry_point_selector: get_selector_from_name(entry).unwrap(), calldata };
    client.call(r, BlockId::Tag(BlockTag::Latest)).await.unwrap_or_else(|e| panic!("{entry}: {e:?}"))
}

async fn wait(client: &Client, tx: Felt) -> TransactionReceiptWithBlockInfo {
    for _ in 0..200 {
        if let Ok(r) = client.get_transaction_receipt(tx).await {
            if let ExecutionResult::Reverted { reason } = r.receipt.execution_result() {
                panic!("tx reverted: {reason}");
            }
            return r;
        }
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
    panic!("tx {tx:#x} not accepted")
}

/// A short ByteArray's Cairo serialization: no full words, one pending word.
fn short_byte_array(s: &str) -> Vec<Felt> {
    vec![Felt::ZERO, cairo_short_string_to_felt(s).unwrap(), Felt::from(s.len() as u64)]
}

#[test]
#[ignore = "needs starknet-devnet; slow"]
fn deploy_and_call_typed_entry_points() {
    let Some(bin) = devnet_binary() else {
        eprintln!("skipped: no starknet-devnet (set HD_DEVNET, or put it in ~/.hyperdrive/bin)");
        return;
    };
    let port = free_port();
    let _devnet = Devnet(
        Command::new(bin)
            .args(["--seed", "0", "--port", &port.to_string()])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("starting starknet-devnet"),
    );
    let rpc = format!("http://127.0.0.1:{port}/rpc");
    let tmp = std::env::temp_dir().join(format!("hd-devnet-{port}"));
    std::fs::create_dir_all(&tmp).unwrap();
    let state = tmp.join("networks.toml");
    let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let client: Client = Arc::new(JsonRpcClient::new(HttpTransport::new(Url::parse(&rpc).unwrap())));
    let start = Instant::now();
    rt.block_on(async {
        while client.chain_id().await.is_err() {
            assert!(start.elapsed() < Duration::from_secs(30), "devnet did not start");
            tokio::time::sleep(Duration::from_millis(200)).await;
        }
    });

    // 1. hyperdrive deploy: registry, value token and precompiles once, then the contracts.
    let out = hyperdrive(&["deploy", "examples/Counter.sol", "--network", &rpc, "--account", "devnet", "--args", "5"], &state);
    assert!(out.contains("deploy     HdRegistry"), "first deploy sets up the network");
    let out2 = hyperdrive(&["deploy", "examples/Token.sol", "--network", &rpc, "--account", "devnet", "--args", "\"Hyper\", \"HYP\", 1000"], &state);
    assert!(out2.contains("(already declared)"), "the second deploy reuses the network setup");
    assert!(!out2.contains("deploy     HdRegistry"), "and does not deploy another registry");
    let counter = deployed("Counter", &rpc);
    let token = deployed("Token", &rpc);

    // 2. hyperdrive call / invoke with Solidity syntax.
    let out = hyperdrive(&["call", "examples/Counter.sol", "count()", "--network", &rpc], &state);
    assert!(out.contains("(5)"), "{out}");

    rt.block_on(async {
        // The account an external tool would use: devnet's first predeployed account.
        let accounts: serde_json::Value = {
            let req = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "devnet_getPredeployedAccounts", "params": {}});
            let mut resp = ureq::post(&rpc).header("Content-Type", "application/json").send(serde_json::to_vec(&req).unwrap()).unwrap();
            serde_json::from_slice(&resp.body_mut().read_to_vec().unwrap()).unwrap()
        };
        let acc = |i: usize, k: &str| Felt::from_hex(accounts["result"][i][k].as_str().unwrap()).unwrap();
        let (me, other) = (acc(0, "address"), acc(1, "address"));
        let chain = client.chain_id().await.unwrap();
        let signer = LocalWallet::from_signing_key(SigningKey::from_secret_scalar(acc(0, "private_key")));
        let mut account = SingleOwnerAccount::new(client.clone(), signer, me, chain, ExecutionEncoding::New);
        account.set_block_id(BlockId::Tag(BlockTag::PreConfirmed));
        let low160 = |a: Felt| Felt::from_bytes_be_slice(&a.to_bytes_be()[12..]);

        // 3. Counter through its typed entry points.
        assert_eq!(call(&client, counter, "count", vec![]).await, vec![Felt::from(5u8), Felt::ZERO]);
        // owner(): the deploying account's 160-bit alias (EthAddress), as msg.sender saw it.
        assert_eq!(call(&client, counter, "owner", vec![]).await, vec![low160(me)]);
        let tx = account
            .execute_v3(vec![Call { to: counter, selector: get_selector_from_name("increment").unwrap(), calldata: vec![] }])
            .send()
            .await
            .unwrap();
        let r = wait(&client, tx.transaction_hash).await;
        let ev: Vec<_> = r.receipt.events().iter().filter(|e| e.from_address == counter).collect();
        assert_eq!(ev.len(), 1, "one Incremented event");
        // EVM log layout (HD0130): keys are the topics as (high, low) felts, data `[len, chunks...]`.
        let topic0 = alloy_primitives::keccak256("Incremented(address,uint256)");
        assert_eq!(ev[0].keys[0], Felt::from_bytes_be_slice(&topic0[..16]));
        assert_eq!(ev[0].keys[1], Felt::from_bytes_be_slice(&topic0[16..]));
        assert_eq!(ev[0].keys[3], Felt::from_bytes_be_slice(&low160(me).to_bytes_be()[16..]));
        assert_eq!(ev[0].data, vec![Felt::from(32u8), Felt::ZERO, Felt::from(6u8)]);
        assert_eq!(call(&client, counter, "count", vec![]).await, vec![Felt::from(6u8), Felt::ZERO]);

        // 4. Token: strings, u8, u256 and ContractAddress arguments.
        assert_eq!(call(&client, token, "name", vec![]).await, short_byte_array("Hyper"));
        assert_eq!(call(&client, token, "symbol", vec![]).await, short_byte_array("HYP"));
        assert_eq!(call(&client, token, "decimals", vec![]).await, vec![Felt::from(18u8)]);
        assert_eq!(call(&client, token, "balance_of", vec![me]).await, vec![Felt::from(1000u16), Felt::ZERO]);
        let tx = account
            .execute_v3(vec![Call {
                to: token,
                selector: get_selector_from_name("transfer").unwrap(),
                calldata: vec![other, Felt::from(250u16), Felt::ZERO],
            }])
            .send()
            .await
            .unwrap();
        let r = wait(&client, tx.transaction_hash).await;
        let ev: Vec<_> = r.receipt.events().iter().filter(|e| e.from_address == token).collect();
        assert_eq!(ev.len(), 1, "one Transfer event");
        let topic0 = alloy_primitives::keccak256("Transfer(address,address,uint256)");
        assert_eq!(ev[0].keys[0], Felt::from_bytes_be_slice(&topic0[..16]));
        assert_eq!(call(&client, token, "balance_of", vec![me]).await, vec![Felt::from(750u16), Felt::ZERO]);
        assert_eq!(call(&client, token, "balance_of", vec![other]).await, vec![Felt::from(250u16), Felt::ZERO]);
        // Dynamic results: (address[], uint256[]) and string.
        let two = Felt::from(2u8);
        assert_eq!(
            call(&client, token, "top_holders", vec![Felt::from(5u8), Felt::ZERO]).await,
            vec![two, low160(me), low160(other), two, Felt::from(750u16), Felt::ZERO, Felt::from(250u16), Felt::ZERO]
        );
        assert_eq!(call(&client, token, "describe", vec![me]).await, short_byte_array("Hyper:HYP balance 750"));
        // int256 is u256 two's complement: signedMath(-7, 2) = (-3, -1, -1, true).
        let neg = |v: u128| vec![Felt::from(u128::MAX - v + 1), Felt::from(u128::MAX)];
        let mut args = neg(7);
        args.extend([two, Felt::ZERO]);
        let mut want = neg(3);
        want.extend(neg(1));
        want.extend(neg(1));
        want.push(Felt::ONE);
        assert_eq!(call(&client, token, "signed_math", args).await, want);
        // A dynamic argument: bytes, then uint256.
        let mut packed = b"hello".to_vec();
        packed.extend([0u8; 31]);
        packed.push(7);
        let h = alloy_primitives::keccak256(&packed);
        let mut args = short_byte_array("hello");
        args.extend([Felt::from(7u8), Felt::ZERO]);
        assert_eq!(
            call(&client, token, "digest", args).await,
            vec![Felt::from_bytes_be_slice(&h[16..]), Felt::from_bytes_be_slice(&h[..16])]
        );
        // The cost of the typed path: the same transfer through the typed
        // entry point and through `__evm_call` (printed, not asserted).
        let mut evm = alloy_primitives::hex::decode("a9059cbb").unwrap();
        evm.extend([0u8; 12]);
        evm.extend(&low160(other).to_bytes_be()[12..]);
        evm.extend([0u8; 31]);
        evm.push(1);
        let mut raw = vec![Felt::from(evm.len() as u64)];
        raw.extend(evm.chunks(16).map(|c| {
            let mut b = [0u8; 16];
            b[..c.len()].copy_from_slice(c);
            Felt::from_bytes_be_slice(&b)
        }));
        let mut evm_calldata = vec![Felt::from(raw.len() as u64)];
        evm_calldata.extend(raw);
        for (label, selector, calldata) in [
            ("typed transfer", "transfer", vec![other, Felt::ONE, Felt::ZERO]),
            ("__evm_call transfer", "__evm_call", evm_calldata),
        ] {
            let call = Call { to: token, selector: get_selector_from_name(selector).unwrap(), calldata };
            let fee = account.execute_v3(vec![call]).estimate_fee().await.unwrap();
            eprintln!("gas      {label:<20} l2_gas {}", fee.l2_gas_consumed);
        }
        // A revert reaches the caller with the EVM revert data.
        let bad = account
            .execute_v3(vec![Call {
                to: token,
                selector: get_selector_from_name("transfer").unwrap(),
                calldata: vec![other, Felt::from(1_000_000u32), Felt::ZERO],
            }])
            .estimate_fee()
            .await;
        let msg = format!("{bad:?}");
        assert!(msg.contains("0x68645f726576657274"), "hd_revert panic data: {msg}");

        // 5. The declared classes: accepted, Sierra 1.x, typed ABI on chain.
        let class_hash = client.get_class_hash_at(BlockId::Tag(BlockTag::Latest), token).await.unwrap();
        let ContractClass::Sierra(class) = client.get_class(BlockId::Tag(BlockTag::Latest), class_hash).await.unwrap() else {
            panic!("Token is not a Sierra class")
        };
        assert_eq!(class.contract_class_version, "0.1.0");
        let abi: serde_json::Value = serde_json::from_str(&class.abi).unwrap();
        let entry = |n: &str| abi.as_array().unwrap().iter().find(|i| i["name"] == n).cloned().unwrap_or_default();
        assert_eq!(entry("transfer")["inputs"][0]["type"], "core::starknet::contract_address::ContractAddress");
        assert_eq!(entry("balance_of")["state_mutability"], "view");
        let ctor = abi.as_array().unwrap().iter().find(|i| i["type"] == "constructor").unwrap();
        let ctor_inputs: Vec<&str> = ctor["inputs"].as_array().unwrap().iter().map(|i| i["name"].as_str().unwrap()).collect();
        assert_eq!(ctor_inputs, ["registry", "name_", "symbol_", "supply"]);
        // The Sierra version in the program header (the first felts) is one devnet accepts: it declared it.
        let local: SierraClass =
            serde_json::from_str(&std::fs::read_to_string(root().join("examples/out/Token/Token.contract_class.json")).unwrap()).unwrap();
        assert_eq!(local.flatten().unwrap().class_hash(), class_hash, "the class on chain is the one hyperdrive built");

        // 6. The typed constructor, as starknet.js or sncast would call it:
        //    [registry, start: u256] through the Universal Deployer.
        let reg = {
            let t = std::fs::read_to_string(&state).unwrap();
            let v: toml::Value = toml::from_str(&t).unwrap();
            Felt::from_hex(v["networks"][&rpc]["registry"].as_str().unwrap()).unwrap()
        };
        let counter_class = client.get_class_hash_at(BlockId::Tag(BlockTag::Latest), counter).await.unwrap();
        let factory = starknet_rust::contract::ContractFactory::new_with_udc(counter_class, &account, starknet_rust::contract::UdcSelector::New);
        let d = factory.deploy_v3(vec![reg, Felt::from(42u8), Felt::ZERO], Felt::from(7u8), false);
        let addr = d.deployed_address();
        let tx = d.send().await.unwrap();
        wait(&client, tx.transaction_hash).await;
        assert_eq!(call(&client, addr, "count", vec![]).await, vec![Felt::from(42u8), Felt::ZERO]);
        assert_eq!(call(&client, addr, "owner", vec![]).await, vec![low160(me)]);

        // The same for the split Token (its codec runs in Token_Ctor):
        // [registry, name: ByteArray, symbol: ByteArray, supply: u256].
        let factory = starknet_rust::contract::ContractFactory::new_with_udc(class_hash, &account, starknet_rust::contract::UdcSelector::New);
        let mut args = vec![reg];
        args.extend(short_byte_array("Typed"));
        args.extend(short_byte_array("TYP"));
        args.extend([Felt::from(99u8), Felt::ZERO]);
        let d = factory.deploy_v3(args, Felt::from(8u8), false);
        let addr = d.deployed_address();
        let tx = d.send().await.unwrap();
        wait(&client, tx.transaction_hash).await;
        assert_eq!(call(&client, addr, "symbol", vec![]).await, short_byte_array("TYP"));
        assert_eq!(call(&client, addr, "balance_of", vec![me]).await, vec![Felt::from(99u8), Felt::ZERO]);
    });
}
