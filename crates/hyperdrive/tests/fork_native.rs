//! Starknet's native tokens as ERC20s, end to end on a devnet fork of
//! Starknet Sepolia: the deployed HdRegistry, Morpho Blue and Uniswap v4
//! PoolManager (registry/state/sepolia.json), the real STRK and ETH token
//! addresses (devnet funds its accounts in both), and accounts with
//! Starknet-sized addresses.
//!
//! 1. The registry admin (impersonated on the fork) runs
//!    `hyperdrive deploy registry/native/src/NativeTokens.sol`: adapter
//!    classes declared, STRK, ETH and USDC linked (registry/native/sepolia.toml).
//! 2. A Morpho Blue market, STRK collateral and ETH loan (FixedOracle, the
//!    deployed AdaptiveCurveIrm, LLTV 86%): a lender supplies ETH; a
//!    borrower supplies STRK collateral, borrows ETH, repays, withdraws the
//!    collateral; the lender withdraws. Each approval is a call of the native
//!    token itself; Morpho pulls with transferFrom through the adapter.
//! 3. A Uniswap v4 ETH/STRK pool on the deployed PoolManager: initialize,
//!    add liquidity and swap through NativeV4Router (unlock, sync, settle,
//!    take).
//!
//! Needs `starknet-devnet` 0.12 (as tests/devnet.rs) and network access to a
//! Sepolia RPC (`HD_FORK_RPC`, default https://starknet-sepolia.drpc.org).
//! Slow (it compiles three contracts and forks Sepolia state on demand):
//!
//!     cargo test -p hyperdrive --test fork_native -- --ignored --nocapture

use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

use alloy_dyn_abi::{DynSolValue, FunctionExt, JsonAbiExt};
use alloy_json_abi::Function;
use alloy_primitives::{Address, I256, U256};
use starknet_rust::accounts::{Account, ExecutionEncoding, SingleOwnerAccount};
use starknet_rust::core::types::{BlockId, BlockTag, Call, ExecutionResult, Felt, FunctionCall};
use starknet_rust::core::utils::get_selector_from_name;
use starknet_rust::providers::jsonrpc::HttpTransport;
use starknet_rust::providers::{JsonRpcClient, Provider, Url};
use starknet_rust::signers::{LocalWallet, SigningKey};

type Client = Arc<JsonRpcClient<HttpTransport>>;
type Acct = SingleOwnerAccount<Client, LocalWallet>;

// Starknet Sepolia (registry/state/sepolia.json, registry/native/sepolia.toml).
const REGISTRY: &str = "0x048dfc8c13ed18b50fca662372b58c937b16deb9cec7e11aad8aa453092d44a1";
const REGISTRY_ADMIN: &str = "0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736";
const MORPHO: &str = "0x06e8176ed6f95fb241dd67418b6a0f0850fb43e48d73a885e1478960afa3253a";
const POOL_MANAGER: &str = "0x035f909f982264784c8039d192ab8d76d5ee7ffa5a2f5149ab8b0800b34c4a51";
const POOL_MANAGER_EVM: &str = "0x9e18a5640a3f0AF8F88570fd6fA92853bc1e6153";
const IRM_EVM: &str = "0xE857646A2442396e7A7f131D1A57451baa30482F";
const STRK: &str = "0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d";
const STRK_EVM: &str = "0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d";
const ETH: &str = "0x049d36570d4e46f48e99674bd3fcc84644ddd6b96f7c741b1562b82f9e004dc7";
const ETH_EVM: &str = "0xd3fCc84644dDD6b96F7C741B1562B82f9e004DC7";
const E18: u128 = 1_000_000_000_000_000_000;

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

fn felt(s: &str) -> Felt {
    Felt::from_hex(s).unwrap()
}

fn addr(s: &str) -> Address {
    s.parse().unwrap()
}

fn low160(f: Felt) -> Address {
    Address::from_slice(&f.to_bytes_be()[12..])
}

fn u(v: u128) -> DynSolValue {
    DynSolValue::Uint(U256::from(v), 256)
}

fn a(x: Address) -> DynSolValue {
    DynSolValue::Address(x)
}

fn rpc_json(rpc: &str, method: &str, params: serde_json::Value) -> serde_json::Value {
    let req = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
    let mut resp = ureq::post(rpc).header("Content-Type", "application/json").send(serde_json::to_vec(&req).unwrap()).unwrap();
    serde_json::from_slice(&resp.body_mut().read_to_vec().unwrap()).unwrap()
}

fn hyperdrive(args: &[&str], state: &std::path::Path, envs: &[(&str, &str)]) -> String {
    let mut c = Command::new(env!("CARGO_BIN_EXE_hyperdrive"));
    c.args(args).env("HD_NETWORKS_FILE", state).current_dir(root());
    for (k, v) in envs {
        c.env(k, v);
    }
    let out = c.output().expect("running hyperdrive");
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(out.status.success(), "hyperdrive {args:?} failed:\n{stderr}");
    eprintln!("{stderr}");
    stderr
}

/// (Starknet address, EVM alias) of a contract `hyperdrive deploy` recorded.
fn deployed(dir: &str, contract: &str, rpc: &str) -> (Felt, Address) {
    let p = root().join(format!("{dir}/out/{contract}/deployments.json"));
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
    (felt(v[rpc]["address"].as_str().unwrap()), addr(v[rpc]["evm_address"].as_str().unwrap()))
}

/// `__evm_call` of `sig(args)` on `to`.
fn evm(to: Felt, sig: &str, args: &[DynSolValue]) -> Call {
    let f = Function::parse(sig).unwrap();
    let data = f.abi_encode_input(args).unwrap();
    let mut raw = vec![Felt::from(data.len() as u64)];
    raw.extend(data.chunks(16).map(|c| {
        let mut b = [0u8; 16];
        b[..c.len()].copy_from_slice(c);
        Felt::from_bytes_be_slice(&b)
    }));
    let mut calldata = vec![Felt::from(raw.len() as u64)];
    calldata.extend(raw);
    Call { to, selector: get_selector_from_name("__evm_call").unwrap(), calldata }
}

/// A native token call as the account (approve(spender, amount)).
fn approve(token: &str, spender: Felt, amount: u128) -> Call {
    Call { to: felt(token), selector: get_selector_from_name("approve").unwrap(), calldata: vec![spender, Felt::from(amount), Felt::ZERO] }
}

async fn send(client: &Client, acct: &Acct, calls: Vec<Call>, what: &str) -> Vec<starknet_rust::core::types::Event> {
    let tx = acct.execute_v3(calls).send().await.unwrap_or_else(|e| panic!("{what}: {e:?}"));
    for _ in 0..600 {
        if let Ok(r) = client.get_transaction_receipt(tx.transaction_hash).await {
            if let ExecutionResult::Reverted { reason } = r.receipt.execution_result() {
                panic!("{what} reverted: {reason}");
            }
            let gas = match &r.receipt {
                starknet_rust::core::types::TransactionReceipt::Invoke(i) => i.execution_resources.l2_gas,
                _ => 0,
            };
            eprintln!("ok       {what:<56} l2 gas {gas:>9}  tx {:#x}", tx.transaction_hash);
            return r.receipt.events().to_vec();
        }
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
    panic!("{what}: not accepted")
}

/// `__evm_call` view: the ABI-decoded results of `sig`.
async fn view(client: &Client, to: Felt, sig: &str, args: &[DynSolValue]) -> Vec<DynSolValue> {
    let c = evm(to, sig, args);
    let r = client
        .call(FunctionCall { contract_address: to, entry_point_selector: c.selector, calldata: c.calldata }, BlockId::Tag(BlockTag::PreConfirmed))
        .await
        .unwrap_or_else(|e| panic!("{sig}: {e:?}"));
    let len = r[1].to_biguint().to_string().parse::<usize>().unwrap();
    let mut bytes: Vec<u8> = r[2..].iter().flat_map(|f| f.to_bytes_be()[16..].to_vec()).collect();
    bytes.truncate(len);
    Function::parse(sig).unwrap().abi_decode_output(&bytes).unwrap_or_else(|e| panic!("{sig}: {e}"))
}

async fn balance(client: &Client, token: &str, of: Felt) -> u128 {
    let r = client
        .call(
            FunctionCall { contract_address: felt(token), entry_point_selector: get_selector_from_name("balance_of").unwrap(), calldata: vec![of] },
            BlockId::Tag(BlockTag::PreConfirmed),
        )
        .await
        .unwrap();
    assert_eq!(r[1], Felt::ZERO);
    r[0].to_biguint().to_string().parse().unwrap()
}

fn as_u(v: &DynSolValue) -> U256 {
    v.as_uint().unwrap().0
}

#[test]
#[ignore = "needs starknet-devnet and a Sepolia RPC; slow"]
fn native_tokens_on_a_sepolia_fork() {
    let Some(bin) = devnet_binary() else {
        eprintln!("skipped: no starknet-devnet (set HD_DEVNET, or put it in ~/.hyperdrive/bin)");
        return;
    };
    let upstream = std::env::var("HD_FORK_RPC").unwrap_or_else(|_| "https://starknet-sepolia.drpc.org".into());
    let port = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let _devnet = Devnet(
        Command::new(bin)
            .args(["--seed", "0", "--port", &port.to_string(), "--fork-network", &upstream])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("starting starknet-devnet"),
    );
    let rpc = format!("http://127.0.0.1:{port}/rpc");
    let tmp = std::env::temp_dir().join(format!("hd-fork-{port}"));
    std::fs::create_dir_all(&tmp).unwrap();
    let state = tmp.join("networks.toml");
    // The fork has Sepolia's registry: deploy uses it instead of deploying one.
    std::fs::write(&state, format!("[networks.\"{rpc}\"]\nregistry = \"{REGISTRY}\"\n")).unwrap();
    let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let client: Client = Arc::new(JsonRpcClient::new(HttpTransport::new(Url::parse(&rpc).unwrap())));
    let start = Instant::now();
    rt.block_on(async {
        while client.chain_id().await.is_err() {
            assert!(start.elapsed() < Duration::from_secs(60), "devnet did not start");
            tokio::time::sleep(Duration::from_millis(300)).await;
        }
    });

    // 1. The registry admin links the native tokens (impersonated: devnet
    //    skips its signature, so any key signs).
    let r = rpc_json(&rpc, "devnet_impersonateAccount", serde_json::json!({"account_address": REGISTRY_ADMIN}));
    assert!(r.get("error").is_none(), "{r}");
    let out = hyperdrive(
        &["deploy", "registry/native/src/NativeTokens.sol", "--network", &rpc, "--private-key-env", "HD_FORK_IMPERSONATED", "--address", REGISTRY_ADMIN],
        &state,
        &[("HD_FORK_IMPERSONATED", "0x1")],
    );
    assert!(out.contains("link       STRK"), "{out}");
    // The fork test's contracts: a fixed-price oracle (1 STRK = 0.0001 ETH,
    // scaled by 1e36) and the v4 router.
    hyperdrive(&["deploy", "registry/native/fork/src/FixedOracle.sol", "--network", &rpc, "--account", "devnet", "--args", "100000000000000000000000000000000"], &state, &[]);
    hyperdrive(&["deploy", "registry/native/fork/src/NativeV4Router.sol", "--network", &rpc, "--account", "devnet", "--args", POOL_MANAGER_EVM], &state, &[]);
    let (_, oracle) = deployed("registry/native/fork", "FixedOracle", &rpc);
    let (router, _) = deployed("registry/native/fork", "NativeV4Router", &rpc);

    rt.block_on(async {
        let accounts = rpc_json(&rpc, "devnet_getPredeployedAccounts", serde_json::json!({}));
        let chain = client.chain_id().await.unwrap();
        let acct = |i: usize| -> (Acct, Felt) {
            let f = |k: &str| felt(accounts["result"][i][k].as_str().unwrap());
            let signer = LocalWallet::from_signing_key(SigningKey::from_secret_scalar(f("private_key")));
            let mut a = SingleOwnerAccount::new(client.clone(), signer, f("address"), chain, ExecutionEncoding::New);
            a.set_block_id(BlockId::Tag(BlockTag::PreConfirmed));
            (a, f("address"))
        };
        let (borrower, b_sn) = acct(0);
        let (lender, l_sn) = acct(1);
        assert!(b_sn > Felt::from_bytes_be_slice(&[1u8; 21]), "a Starknet-sized address");
        let (b_evm, l_evm) = (low160(b_sn), low160(l_sn));
        let morpho = felt(MORPHO);

        // 2. Morpho Blue: ETH loan, STRK collateral.
        let params = DynSolValue::Tuple(vec![a(addr(ETH_EVM)), a(addr(STRK_EVM)), a(oracle), a(addr(IRM_EVM)), u(860_000_000_000_000_000)]);
        const MP: &str = "(address,address,address,address,uint256)";
        send(&client, &borrower, vec![evm(morpho, &format!("createMarket({MP})"), std::slice::from_ref(&params))], "Morpho createMarket(ETH loan, STRK collateral)").await;
        let id = alloy_primitives::keccak256(params.abi_encode());
        let id = DynSolValue::FixedBytes(id, 32);

        let supplied = E18;
        let m_eth = balance(&client, ETH, morpho).await;
        send(
            &client,
            &lender,
            vec![approve(ETH, morpho, supplied), evm(morpho, &format!("supply({MP},uint256,uint256,address,bytes)"), &[params.clone(), u(supplied), u(0), a(l_evm), DynSolValue::Bytes(vec![])])],
            "lender: ETH.approve(Morpho) + supply 1 ETH",
        )
        .await;
        assert_eq!(balance(&client, ETH, morpho).await, m_eth + supplied, "Morpho pulled the lender's ETH");

        let collateral = 100 * E18;
        let m_strk = balance(&client, STRK, morpho).await;
        send(
            &client,
            &borrower,
            vec![approve(STRK, morpho, collateral), evm(morpho, &format!("supplyCollateral({MP},uint256,address,bytes)"), &[params.clone(), u(collateral), a(b_evm), DynSolValue::Bytes(vec![])])],
            "borrower: STRK.approve(Morpho) + supplyCollateral 100 STRK",
        )
        .await;
        assert_eq!(balance(&client, STRK, morpho).await, m_strk + collateral, "Morpho pulled the borrower's STRK");

        let borrowed = 5 * E18 / 1000;
        let b_eth = balance(&client, ETH, b_sn).await;
        send(&client, &borrower, vec![evm(morpho, &format!("borrow({MP},uint256,uint256,address,address)"), &[params.clone(), u(borrowed), u(0), a(b_evm), a(b_evm)])], "borrower: borrow 0.005 ETH to itself").await;
        assert_eq!(balance(&client, ETH, b_sn).await, b_eth + borrowed, "the borrowed ETH reached the borrower's Starknet account");
        let pos = view(&client, morpho, "position(bytes32,address) returns (uint256,uint128,uint128)", &[id.clone(), a(b_evm)]).await;
        assert_eq!(as_u(&pos[2]), U256::from(collateral));
        let shares = as_u(&pos[1]);
        assert!(shares > U256::ZERO);

        // A receiver that is not the transaction's account has no known
        // Starknet address: the adapter refuses to pay it (fail closed).
        let stranger = addr("0x00000000000000000000000000000000c0ffee01");
        let bad = borrower
            .execute_v3(vec![evm(morpho, &format!("borrow({MP},uint256,uint256,address,address)"), &[params.clone(), u(1000), u(0), a(b_evm), a(stranger)])])
            .estimate_fee()
            .await;
        let msg = format!("{bad:?}");
        assert!(bad.is_err(), "paying an unknown account must fail");
        eprintln!("ok       borrow to an unknown account fails closed ({} chars of revert)", msg.len());

        // Repay all by shares (interest accrues per second), then withdraw the collateral.
        let b_eth = balance(&client, ETH, b_sn).await;
        send(
            &client,
            &borrower,
            vec![approve(ETH, morpho, borrowed * 2), evm(morpho, &format!("repay({MP},uint256,uint256,address,bytes)"), &[params.clone(), u(0), DynSolValue::Uint(shares, 256), a(b_evm), DynSolValue::Bytes(vec![])])],
            "borrower: ETH.approve(Morpho) + repay all shares",
        )
        .await;
        let repaid = b_eth - balance(&client, ETH, b_sn).await;
        assert!(repaid >= borrowed && repaid < borrowed + borrowed / 100, "repaid {repaid}");
        let b_strk = balance(&client, STRK, b_sn).await;
        let m_strk = balance(&client, STRK, morpho).await;
        send(&client, &borrower, vec![evm(morpho, &format!("withdrawCollateral({MP},uint256,address,address)"), &[params.clone(), u(collateral), a(b_evm), a(b_evm)])], "borrower: withdrawCollateral 100 STRK").await;
        assert_eq!(balance(&client, STRK, morpho).await, m_strk - collateral);
        // The borrower pays the fee in STRK too: at least the collateral minus a fee came back.
        assert!(balance(&client, STRK, b_sn).await > b_strk + collateral - E18, "the collateral came back");
        let pos = view(&client, morpho, "position(bytes32,address) returns (uint256,uint128,uint128)", &[id.clone(), a(b_evm)]).await;
        assert_eq!((as_u(&pos[1]), as_u(&pos[2])), (U256::ZERO, U256::ZERO));
        let l_eth = balance(&client, ETH, l_sn).await;
        send(&client, &lender, vec![evm(morpho, &format!("withdraw({MP},uint256,uint256,address,address)"), &[params.clone(), u(supplied / 2), u(0), a(l_evm), a(l_evm)])], "lender: withdraw 0.5 ETH").await;
        assert_eq!(balance(&client, ETH, l_sn).await, l_eth + supplied / 2);

        // 3. Uniswap v4: an ETH/STRK pool (currency0 is the lower alias).
        let pm = felt(POOL_MANAGER);
        assert!(addr(ETH_EVM) < addr(STRK_EVM));
        let key = DynSolValue::Tuple(vec![
            a(addr(ETH_EVM)),
            a(addr(STRK_EVM)),
            DynSolValue::Uint(U256::from(3000), 24),
            DynSolValue::Int(I256::try_from(60).unwrap(), 24),
            a(Address::ZERO),
        ]);
        const KEY: &str = "(address,address,uint24,int24,address)";
        send(&client, &borrower, vec![evm(pm, &format!("initialize({KEY},uint160)"), &[key.clone(), DynSolValue::Uint(U256::from(1u128) << 96, 160)])], "PoolManager initialize ETH/STRK at price 1").await;
        let (pm_eth, pm_strk) = (balance(&client, ETH, pm).await, balance(&client, STRK, pm).await);
        let int24 = |v: i64| DynSolValue::Int(I256::try_from(v).unwrap(), 24);
        send(
            &client,
            &borrower,
            vec![
                approve(ETH, router, 10 * E18),
                approve(STRK, router, 10 * E18),
                evm(router, &format!("addLiquidity({KEY},int24,int24,int256)"), &[key.clone(), int24(-600), int24(600), DynSolValue::Int(I256::try_from(10 * E18).unwrap(), 256)]),
            ],
            "approve router on ETH and STRK + addLiquidity",
        )
        .await;
        let (pm_eth2, pm_strk2) = (balance(&client, ETH, pm).await, balance(&client, STRK, pm).await);
        assert!(pm_eth2 > pm_eth && pm_strk2 > pm_strk, "the PoolManager holds both tokens");
        eprintln!("ok       liquidity: {} wei ETH, {} wei STRK", pm_eth2 - pm_eth, pm_strk2 - pm_strk);

        let b_eth = balance(&client, ETH, b_sn).await;
        let into = E18 / 100;
        send(
            &client,
            &borrower,
            vec![evm(router, &format!("swap({KEY},bool,int256,uint160)"), &[key.clone(), DynSolValue::Bool(true), DynSolValue::Int(-I256::try_from(into).unwrap(), 256), DynSolValue::Uint(U256::from(4295128740u64), 160)])],
            "swap 0.01 ETH for STRK (exact in)",
        )
        .await;
        assert_eq!(balance(&client, ETH, b_sn).await, b_eth - into, "the swap took exactly 0.01 ETH");
        let got = balance(&client, STRK, pm).await;
        assert!(got < pm_strk2, "STRK left the PoolManager");
        assert_eq!(balance(&client, ETH, pm).await, pm_eth2 + into);
        eprintln!("ok       swap: {} wei STRK out", pm_strk2 - got);
    });
}
