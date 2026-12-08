//! Governance of the deployed protocols by STRK holders, end to end on a
//! devnet fork of Starknet Sepolia (registry/governance):
//!
//! 1. Two holders lock STRK into vSTRK and delegate to themselves
//!    (`lock_and_delegate` on the STRK token).
//! 2. The registry admin (impersonated) deploys VSTRKVotes, which links
//!    vSTRK's alias and declares its adapter; a devnet account deploys
//!    GovTimelock, HyperGovernor and TokenStreams, gives the Governor the
//!    proposer and canceller roles and renounces the timelock admin role.
//! 3. The owner of Morpho Blue and the Uniswap v4 PoolManager (the same
//!    account, impersonated) hands both to the timelock; the timelock gets
//!    10 STRK.
//! 4. Proposal 1, Morpho `enableLltv(91.5%)`: propose, vote (for and
//!    against), queue, execute.
//! 5. Proposal 2: the timelock approves TokenStreams on STRK and starts a
//!    stream of 0.001 STRK per second for 3600 s to a third account, which
//!    withdraws what has accrued.
//!
//! Time moves with `devnet_increaseTime`. Needs `starknet-devnet` 0.12 and a
//! Sepolia RPC (`HD_FORK_RPC`, default https://starknet-sepolia.drpc.org):
//!
//!     cargo test -p hyperdrive --test fork_governance -- --ignored --nocapture

use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

use alloy_dyn_abi::{DynSolValue, FunctionExt, JsonAbiExt};
use alloy_json_abi::Function;
use alloy_primitives::{Address, U256};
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
/// The HdRegistry admin, which also owns Morpho Blue and the PoolManager.
const OWNER: &str = "0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736";
const MORPHO: &str = "0x06e8176ed6f95fb241dd67418b6a0f0850fb43e48d73a885e1478960afa3253a";
const MORPHO_EVM: &str = "0xbe4b1E3036602Ad28c41171383C0a34F28781A3e";
const POOL_MANAGER: &str = "0x035f909f982264784c8039d192ab8d76d5ee7ffa5a2f5149ab8b0800b34c4a51";
const STRK: &str = "0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d";
const STRK_EVM: &str = "0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d";
const VSTRK: &str = "0x035c332b8de00874e702b4831c84b22281fb3246f714475496d74e644f35d492";
const E18: u128 = 1_000_000_000_000_000_000;
const LLTV: u128 = 915_000_000_000_000_000;
// Demo parameters (registry/governance/README.md).
const VOTING_DELAY: u64 = 60;
const VOTING_PERIOD: u64 = 300;
const TIMELOCK_DELAY: u64 = 60;
const RATE: u128 = E18 / 1000;
const DURATION: u64 = 3600;
const DIR: &str = "registry/governance";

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

fn to_u128(f: Felt) -> u128 {
    f.to_biguint().to_string().parse().unwrap()
}

fn rpc_json(rpc: &str, method: &str, params: serde_json::Value) -> serde_json::Value {
    let req = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
    let mut resp = ureq::post(rpc).header("Content-Type", "application/json").send(serde_json::to_vec(&req).unwrap()).unwrap();
    serde_json::from_slice(&resp.body_mut().read_to_vec().unwrap()).unwrap()
}

/// Moves the devnet clock forward (devnet mines a block at the new time).
fn increase_time(rpc: &str, secs: u64) {
    let r = rpc_json(rpc, "devnet_increaseTime", serde_json::json!({"time": secs}));
    assert!(r.get("error").is_none(), "{r}");
}

/// Fees in fri (1e-18 STRK) and transactions, summed over the test.
#[derive(Default)]
struct Tally {
    txs: u32,
    fri: u128,
}

impl Tally {
    /// Adds the `(fee N STRK)` amounts `hyperdrive deploy` printed.
    fn add_cli(&mut self, out: &str) {
        for part in out.split("(fee ").skip(1) {
            let Some(num) = part.split(" STRK").next() else { continue };
            let Ok(v) = num.trim().parse::<f64>() else { continue };
            self.txs += 1;
            self.fri += (v * 1e18) as u128;
        }
    }
}

fn hyperdrive(args: &[&str], state: &std::path::Path, envs: &[(&str, &str)], tally: &mut Tally) -> String {
    let mut c = Command::new(env!("CARGO_BIN_EXE_hyperdrive"));
    c.args(args).env("HD_NETWORKS_FILE", state).current_dir(root().join(DIR));
    for (k, v) in envs {
        c.env(k, v);
    }
    let out = c.output().expect("running hyperdrive");
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(out.status.success(), "hyperdrive {args:?} failed:\n{stderr}");
    eprintln!("{stderr}");
    tally.add_cli(&stderr);
    stderr
}

/// (Starknet address, EVM alias) of a contract `hyperdrive deploy` recorded.
fn deployed(contract: &str, rpc: &str) -> (Felt, Address) {
    let p = root().join(format!("{DIR}/out/{contract}/deployments.json"));
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
    (felt(v[rpc]["address"].as_str().unwrap()), addr(v[rpc]["evm_address"].as_str().unwrap()))
}

/// ABI calldata of `sig(args)`.
fn encode(sig: &str, args: &[DynSolValue]) -> Vec<u8> {
    Function::parse(sig).unwrap().abi_encode_input(args).unwrap()
}

/// `__evm_call` of `sig(args)` on `to`.
fn evm(to: Felt, sig: &str, args: &[DynSolValue]) -> Call {
    let data = encode(sig, args);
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

/// A native Cairo call.
fn native(to: &str, entry: &str, calldata: Vec<Felt>) -> Call {
    Call { to: felt(to), selector: get_selector_from_name(entry).unwrap(), calldata }
}

/// Sends `calls` as one transaction; returns its fee in fri.
async fn send(client: &Client, acct: &Acct, calls: Vec<Call>, what: &str, tally: &mut Tally) -> u128 {
    let tx = acct.execute_v3(calls).send().await.unwrap_or_else(|e| panic!("{what}: {e:?}"));
    for _ in 0..600 {
        if let Ok(r) = client.get_transaction_receipt(tx.transaction_hash).await {
            if let ExecutionResult::Reverted { reason } = r.receipt.execution_result() {
                panic!("{what} reverted: {reason}");
            }
            let (gas, fee) = match &r.receipt {
                starknet_rust::core::types::TransactionReceipt::Invoke(i) => (i.execution_resources.l2_gas, to_u128(i.actual_fee.amount)),
                _ => panic!("{what}: not an invoke receipt"),
            };
            tally.txs += 1;
            tally.fri += fee;
            eprintln!("ok       {what:<60} l2 gas {gas:>10}  fee {:>8.4} STRK", fee as f64 / 1e18);
            return fee;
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

async fn view_u(client: &Client, to: Felt, sig: &str, args: &[DynSolValue]) -> U256 {
    view(client, to, sig, args).await[0].as_uint().unwrap().0
}

/// A native view returning a u256 (low, high).
async fn native_u256(client: &Client, to: &str, entry: &str, calldata: Vec<Felt>) -> u128 {
    let r = client
        .call(FunctionCall { contract_address: felt(to), entry_point_selector: get_selector_from_name(entry).unwrap(), calldata }, BlockId::Tag(BlockTag::PreConfirmed))
        .await
        .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
    assert_eq!(r[1], Felt::ZERO);
    to_u128(r[0])
}

async fn strk_balance(client: &Client, of: Felt) -> u128 {
    native_u256(client, STRK, "balance_of", vec![of]).await
}

/// A proposal: targets, values, calldatas, description.
struct Proposal {
    targets: Vec<Address>,
    calldatas: Vec<Vec<u8>>,
    description: String,
}

impl Proposal {
    fn args(&self, last: DynSolValue) -> Vec<DynSolValue> {
        vec![
            DynSolValue::Array(self.targets.iter().map(|t| a(*t)).collect()),
            DynSolValue::Array(self.targets.iter().map(|_| u(0)).collect()),
            DynSolValue::Array(self.calldatas.iter().map(|c| DynSolValue::Bytes(c.clone())).collect()),
            last,
        ]
    }
    fn hash(&self) -> DynSolValue {
        DynSolValue::FixedBytes(alloy_primitives::keccak256(self.description.as_bytes()), 32)
    }
}

const PROPOSE: &str = "propose(address[],uint256[],bytes[],string)";
const QUEUE: &str = "queue(address[],uint256[],bytes[],bytes32)";
const EXECUTE: &str = "execute(address[],uint256[],bytes[],bytes32)";
const STATE: &str = "state(uint256) returns (uint8)";

/// Runs `p` through the Governor: propose (by `voters[0]`), wait the voting
/// delay, vote (`support[i]` by `voters[i]`), wait the voting period, queue,
/// wait the timelock delay, execute. Returns the votes (against, for, abstain).
#[allow(clippy::too_many_arguments)]
async fn pass(client: &Client, rpc: &str, gov: Felt, p: &Proposal, voters: &[&Acct], support: &[u8], tally: &mut Tally, label: &str) -> [U256; 3] {
    let id = view_u(client, gov, "hashProposal(address[],uint256[],bytes[],bytes32) returns (uint256)", &p.args(p.hash())).await;
    let idv = DynSolValue::Uint(id, 256);
    send(client, voters[0], vec![evm(gov, PROPOSE, &p.args(DynSolValue::String(p.description.clone())))], &format!("{label}: propose"), tally).await;
    assert_eq!(view_u(client, gov, STATE, std::slice::from_ref(&idv)).await, U256::from(0), "Pending");
    increase_time(rpc, VOTING_DELAY + 1);
    assert_eq!(view_u(client, gov, STATE, std::slice::from_ref(&idv)).await, U256::from(1), "Active");
    for (v, s) in voters.iter().zip(support) {
        let what = format!("{label}: castVote({})", ["against", "for", "abstain"][*s as usize]);
        send(client, v, vec![evm(gov, "castVote(uint256,uint8)", &[idv.clone(), DynSolValue::Uint(U256::from(*s), 8)])], &what, tally).await;
    }
    let votes = view(client, gov, "proposalVotes(uint256) returns (uint256,uint256,uint256)", std::slice::from_ref(&idv)).await;
    let snapshot = view_u(client, gov, "proposalSnapshot(uint256) returns (uint256)", std::slice::from_ref(&idv)).await;
    let quorum = view_u(client, gov, "quorum(uint256) returns (uint256)", &[DynSolValue::Uint(snapshot, 256)]).await;
    eprintln!(
        "ok       {label}: against {} for {} abstain {} (vSTRK), quorum {} at timestamp {snapshot}",
        votes[0].as_uint().unwrap().0,
        votes[1].as_uint().unwrap().0,
        votes[2].as_uint().unwrap().0,
        quorum
    );
    increase_time(rpc, VOTING_PERIOD + 1);
    assert_eq!(view_u(client, gov, STATE, std::slice::from_ref(&idv)).await, U256::from(4), "Succeeded");
    send(client, voters[0], vec![evm(gov, QUEUE, &p.args(p.hash()))], &format!("{label}: queue"), tally).await;
    assert_eq!(view_u(client, gov, STATE, std::slice::from_ref(&idv)).await, U256::from(5), "Queued");
    increase_time(rpc, TIMELOCK_DELAY + 1);
    send(client, voters[0], vec![evm(gov, EXECUTE, &p.args(p.hash()))], &format!("{label}: execute"), tally).await;
    assert_eq!(view_u(client, gov, STATE, std::slice::from_ref(&idv)).await, U256::from(7), "Executed");
    let _ = id;
    [votes[0].as_uint().unwrap().0, votes[1].as_uint().unwrap().0, votes[2].as_uint().unwrap().0]
}

#[test]
#[ignore = "needs starknet-devnet and a Sepolia RPC; slow"]
fn governance_on_a_sepolia_fork() {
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
    let tmp = std::env::temp_dir().join(format!("hd-fork-gov-{port}"));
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
    let mut tally = Tally::default();
    let accounts = rpc_json(&rpc, "devnet_getPredeployedAccounts", serde_json::json!({}));
    let chain = rt.block_on(client.chain_id()).unwrap();
    let acct = |i: usize| -> (Acct, Felt) {
        let f = |k: &str| felt(accounts["result"][i][k].as_str().unwrap());
        let signer = LocalWallet::from_signing_key(SigningKey::from_secret_scalar(f("private_key")));
        let mut a = SingleOwnerAccount::new(client.clone(), signer, f("address"), chain, ExecutionEncoding::New);
        a.set_block_id(BlockId::Tag(BlockTag::PreConfirmed));
        (a, f("address"))
    };
    let (alice, alice_sn) = acct(0);
    let (bob, bob_sn) = acct(1);
    let (carol, carol_sn) = acct(2);
    // The owner, impersonated: devnet skips its signature, so any key signs.
    let r = rpc_json(&rpc, "devnet_impersonateAccount", serde_json::json!({"account_address": OWNER}));
    assert!(r.get("error").is_none(), "{r}");
    let owner = {
        let signer = LocalWallet::from_signing_key(SigningKey::from_secret_scalar(Felt::ONE));
        let mut a = SingleOwnerAccount::new(client.clone(), signer, felt(OWNER), chain, ExecutionEncoding::New);
        a.set_block_id(BlockId::Tag(BlockTag::PreConfirmed));
        a
    };

    // 1. Lock STRK into vSTRK and delegate: alice 300, bob 100.
    rt.block_on(async {
        let locking = client
            .call(FunctionCall { contract_address: felt(STRK), entry_point_selector: get_selector_from_name("get_locking_contract").unwrap(), calldata: vec![] }, BlockId::Tag(BlockTag::PreConfirmed))
            .await
            .unwrap();
        assert_eq!(locking[0], felt(VSTRK), "STRK's locking contract is vSTRK");
        let supply_before = native_u256(&client, VSTRK, "total_supply", vec![]).await;
        for (who, sn, amount, name) in [(&alice, alice_sn, 300 * E18, "alice"), (&bob, bob_sn, 100 * E18, "bob")] {
            send(&client, who, vec![native(STRK, "lock_and_delegate", vec![sn, Felt::from(amount), Felt::ZERO])], &format!("{name}: STRK.lock_and_delegate(self, {})", amount / E18), &mut tally).await;
            assert_eq!(native_u256(&client, VSTRK, "get_votes", vec![sn]).await, amount, "{name}'s votes");
        }
        assert_eq!(native_u256(&client, VSTRK, "total_supply", vec![]).await, supply_before + 400 * E18);
    });

    // 2. Deploy: VSTRKVotes as the registry admin (links vSTRK), the rest by alice.
    let out = hyperdrive(
        &["deploy", "src/VSTRKVotes.sol", "--network", &rpc, "--private-key-env", "HD_FORK_IMPERSONATED", "--address", OWNER],
        &state,
        &[("HD_FORK_IMPERSONATED", "0x1")],
        &mut tally,
    );
    assert!(out.contains("VSTRK"), "{out}");
    let (votes, votes_evm) = deployed("VSTRKVotes", &rpc);
    let delay = TIMELOCK_DELAY.to_string();
    hyperdrive(
        &["deploy", "src/GovTimelock.sol", "--network", &rpc, "--account", "devnet", "--args", &format!("{delay}, [], [0x0000000000000000000000000000000000000000], $deployer")],
        &state,
        &[],
        &mut tally,
    );
    let (timelock, timelock_evm) = deployed("GovTimelock", &rpc);
    let gov_args = format!("\"hyperdrive STRK Governor\", {votes_evm}, {timelock_evm}, {VOTING_DELAY}, {VOTING_PERIOD}, 1000000000000000000, 4");
    hyperdrive(&["deploy", "src/HyperGovernor.sol", "--network", &rpc, "--account", "devnet", "--args", &gov_args], &state, &[], &mut tally);
    let (gov, gov_evm) = deployed("HyperGovernor", &rpc);
    hyperdrive(&["deploy", "src/TokenStreams.sol", "--network", &rpc, "--account", "devnet"], &state, &[], &mut tally);
    let (streams, streams_evm) = deployed("TokenStreams", &rpc);

    rt.block_on(async {
        // The votes source reads vSTRK through the adapter, on the timestamp clock.
        let mode = view(&client, votes, "CLOCK_MODE() returns (string)", &[]).await;
        assert_eq!(mode[0].as_str().unwrap(), "mode=timestamp");
        assert_eq!(view(&client, gov, "CLOCK_MODE() returns (string)", &[]).await[0].as_str().unwrap(), "mode=timestamp");
        let clock = view_u(&client, votes, "clock() returns (uint48)", &[]).await;
        let supply = native_u256(&client, VSTRK, "total_supply", vec![]).await;
        let past = view_u(&client, votes, "getPastTotalSupply(uint256) returns (uint256)", &[DynSolValue::Uint(clock - U256::from(1), 256)]).await;
        assert_eq!(past, U256::from(supply), "vSTRK's supply through the adapter");
        // An account's votes need the account's Starknet address, which the
        // adapter knows only inside that account's transaction (castVote,
        // propose). A read-only call has no transaction account: the alias
        // reads as the number it is, which holds no votes. Off-chain readers
        // ask vSTRK (get_votes) directly.
        assert_eq!(view_u(&client, votes, "getVotes(address) returns (uint256)", &[a(low160(alice_sn))]).await, U256::ZERO);

        // Timelock roles: the Governor proposes and cancels, anyone executes, no admin.
        let role = |s: &str| DynSolValue::FixedBytes(alloy_primitives::keccak256(s.as_bytes()), 32);
        let admin = DynSolValue::FixedBytes(alloy_primitives::B256::ZERO, 32);
        send(
            &client,
            &alice,
            vec![
                evm(timelock, "grantRole(bytes32,address)", &[role("PROPOSER_ROLE"), a(gov_evm)]),
                evm(timelock, "grantRole(bytes32,address)", &[role("CANCELLER_ROLE"), a(gov_evm)]),
                evm(timelock, "renounceRole(bytes32,address)", &[admin.clone(), a(low160(alice_sn))]),
            ],
            "timelock: grant proposer + canceller to the Governor, renounce admin",
            &mut tally,
        )
        .await;
        let has = |r: DynSolValue, who: Address| {
            let client = client.clone();
            async move { view(&client, timelock, "hasRole(bytes32,address) returns (bool)", &[r, a(who)]).await[0].as_bool().unwrap() }
        };
        assert!(has(role("PROPOSER_ROLE"), gov_evm).await);
        assert!(!has(admin, low160(alice_sn)).await, "no admin left");

        // 3. The owner hands Morpho Blue and the PoolManager to the timelock;
        //    the timelock gets 10 STRK.
        let morpho = felt(MORPHO);
        let pm = felt(POOL_MANAGER);
        let owner_evm = low160(felt(OWNER));
        assert_eq!(view(&client, morpho, "owner() returns (address)", &[]).await[0].as_address().unwrap(), owner_evm);
        assert_eq!(view(&client, pm, "owner() returns (address)", &[]).await[0].as_address().unwrap(), owner_evm);
        send(
            &client,
            &owner,
            vec![evm(morpho, "setOwner(address)", &[a(timelock_evm)]), evm(pm, "transferOwnership(address)", &[a(timelock_evm)])],
            "owner: Morpho.setOwner + PoolManager.transferOwnership (timelock)",
            &mut tally,
        )
        .await;
        assert_eq!(view(&client, morpho, "owner() returns (address)", &[]).await[0].as_address().unwrap(), timelock_evm);
        assert_eq!(view(&client, pm, "owner() returns (address)", &[]).await[0].as_address().unwrap(), timelock_evm);
        send(&client, &alice, vec![native(STRK, "transfer", vec![timelock, Felt::from(10 * E18), Felt::ZERO])], "alice: STRK.transfer(timelock, 10)", &mut tally).await;
        // The old owner cannot act any more.
        let bad = owner.execute_v3(vec![evm(morpho, "enableLltv(uint256)", &[u(LLTV)])]).estimate_fee().await;
        assert!(bad.is_err(), "the old owner is no longer Morpho's owner");

        // 4. Proposal 1: Morpho enableLltv(91.5%). The proposer's votes are
        //    read at clock() - 1: let a second pass since the lock.
        increase_time(&rpc, 2);
        let enabled = |l: u128| {
            let client = client.clone();
            async move { view(&client, morpho, "isLltvEnabled(uint256) returns (bool)", &[u(l)]).await[0].as_bool().unwrap() }
        };
        assert!(!enabled(LLTV).await);
        let p1 = Proposal {
            targets: vec![addr(MORPHO_EVM)],
            calldatas: vec![encode("enableLltv(uint256)", &[u(LLTV)])],
            description: "Enable LLTV 91.5% on Morpho Blue".into(),
        };
        let v1 = pass(&client, &rpc, gov, &p1, &[&alice, &bob], &[1, 0], &mut tally, "proposal 1").await;
        assert!(enabled(LLTV).await, "the timelock enabled the LLTV on Morpho Blue");
        // castVote read each voter's locked STRK through the adapter.
        assert_eq!(v1, [U256::from(100 * E18), U256::from(300 * E18), U256::ZERO], "against bob, for alice");

        // 5. Proposal 2: a STRK stream from the timelock to carol.
        let deposit = RATE * DURATION as u128;
        let p2 = Proposal {
            targets: vec![addr(STRK_EVM), streams_evm],
            calldatas: vec![
                encode("approve(address,uint256)", &[a(streams_evm), u(deposit)]),
                encode("create(address,address,uint128,uint64)", &[
                    a(low160(carol_sn)),
                    a(addr(STRK_EVM)),
                    DynSolValue::Uint(U256::from(RATE), 128),
                    DynSolValue::Uint(U256::from(DURATION), 64),
                ]),
            ],
            description: "Stream 3.6 STRK to carol over one hour".into(),
        };
        let t_strk = strk_balance(&client, timelock).await;
        let v2 = pass(&client, &rpc, gov, &p2, &[&alice, &bob], &[1, 1], &mut tally, "proposal 2").await;
        assert_eq!(v2, [U256::ZERO, U256::from(400 * E18), U256::ZERO]);
        assert_eq!(strk_balance(&client, timelock).await, t_strk - deposit, "the timelock paid the deposit");
        assert_eq!(strk_balance(&client, streams).await, deposit, "TokenStreams holds it");
        let s = view(&client, streams, "streams(uint256) returns ((address,address,address,uint128,uint64,uint64,uint256))", &[u(0)]).await;
        let s = s[0].as_tuple().unwrap();
        assert_eq!(s[0].as_address().unwrap(), timelock_evm, "payer");
        assert_eq!(s[1].as_address().unwrap(), low160(carol_sn), "recipient");
        assert_eq!(s[2].as_address().unwrap(), addr(STRK_EVM), "token");

        increase_time(&rpc, 120);
        let c_before = strk_balance(&client, carol_sn).await;
        let fee = send(&client, &carol, vec![evm(streams, "withdraw(uint256)", &[u(0)])], "carol: streams.withdraw(0)", &mut tally).await;
        let got = deposit - strk_balance(&client, streams).await;
        assert!(got >= 120 * RATE && got < deposit, "accrued for at least 120 s: {got}");
        assert_eq!(strk_balance(&client, carol_sn).await + fee, c_before + got, "carol's account received the STRK");
        eprintln!("ok       carol withdrew {} STRK ({} s of stream)", got as f64 / 1e18, got / RATE);
        let bad = bob.execute_v3(vec![evm(streams, "withdraw(uint256)", &[u(0)])]).estimate_fee().await;
        assert!(bad.is_err(), "only the recipient withdraws");
    });
    eprintln!("total    {} transactions, {:.4} STRK in fees (devnet fork prices)", tally.txs, tally.fri as f64 / 1e18);
}
