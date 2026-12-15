//! Starknet networks and accounts for `deploy`, `call` and `invoke`.
//!
//! Per-network state lives in `~/.hyperdrive/networks.toml`: the RPC URL
//! (for named networks) and the hyperdrive infrastructure deployed there
//! (the HdRegistry and its value token). Everything recorded is checked
//! against the chain before use, so a restarted devnet is set up again.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

use anyhow::{Context, Result, anyhow, bail};
use serde::{Deserialize, Serialize};
use starknet_rust::accounts::{ExecutionEncoding, SingleOwnerAccount};
use starknet_rust::core::types::{
    BlockId, BlockTag, ExecutionResult, Felt, FunctionCall, StarknetError, TransactionReceipt, TransactionReceiptWithBlockInfo,
};
use starknet_rust::providers::jsonrpc::{HttpTransport, HttpTransportError, JsonRpcMethod, JsonRpcResponse, JsonRpcTransport};
use starknet_rust::providers::ProviderRequestData;
use starknet_rust::providers::{JsonRpcClient, Provider, ProviderError, Url};
use starknet_rust::signers::{LocalWallet, SigningKey};

pub type Client = Arc<JsonRpcClient<RetryTransport>>;

/// HTTP transport that retries transient node errors on reads.
///
/// Public RPCs (drpc) balance requests over nodes that differ: a node may
/// answer -32601 "method not available" for a method its neighbour serves,
/// or "Temporary internal error" (code 19). Reads are retried up to 8 times,
/// 1.5 s apart. Transaction submissions (`add*`) are never retried here:
/// a resend could double-submit; `retry_stale` handles those by nonce.
/// `simulateTransactions` keeps its -32601, which callers read as "this
/// node has no simulate" and fall back to `estimateFee`.
pub struct RetryTransport(HttpTransport);

fn transient(method: JsonRpcMethod, code: i64, message: &str) -> bool {
    (code == -32601 && !matches!(method, JsonRpcMethod::SimulateTransactions))
        || code == 19
        || message.contains("Temporary internal error")
}

fn is_submit(method: JsonRpcMethod) -> bool {
    matches!(
        method,
        JsonRpcMethod::AddInvokeTransaction | JsonRpcMethod::AddDeclareTransaction | JsonRpcMethod::AddDeployAccountTransaction
    )
}

#[async_trait::async_trait]
impl JsonRpcTransport for RetryTransport {
    type Error = HttpTransportError;

    async fn send_request<P, R>(&self, method: JsonRpcMethod, params: P) -> std::result::Result<JsonRpcResponse<R>, Self::Error>
    where
        P: serde::Serialize + Send + Sync,
        R: serde::de::DeserializeOwned + Send,
    {
        let mut tries = 0;
        loop {
            let r = self.0.send_request(method, &params).await;
            let retry = !is_submit(method)
                && match &r {
                    Ok(JsonRpcResponse::Error { error, .. }) => transient(method, error.code, &error.message),
                    Err(_) => true,
                    Ok(_) => false,
                };
            if !retry || tries >= 8 {
                return r;
            }
            tries += 1;
            tokio::time::sleep(std::time::Duration::from_millis(1500)).await;
        }
    }

    async fn send_requests<R>(&self, requests: R) -> std::result::Result<Vec<JsonRpcResponse<serde_json::Value>>, Self::Error>
    where
        R: AsRef<[ProviderRequestData]> + Send + Sync,
    {
        self.0.send_requests(requests).await
    }
}
pub type Acct = SingleOwnerAccount<Client, LocalWallet>;

/// The local devnet's default RPC endpoint.
pub const DEVNET_RPC: &str = "http://127.0.0.1:5050/rpc";

/// ETH and STRK: the same addresses on mainnet, Sepolia and devnet.
pub const ETH: &str = "0x049d36570d4e46f48e99674bd3fcc84644ddd6b96f7c741b1562b82f9e004dc7";
pub const STRK: &str = "0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d";

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct State {
    #[serde(default)]
    pub networks: BTreeMap<String, NetState>,
}

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct NetState {
    /// JSON-RPC endpoint of a named network.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rpc: Option<String>,
    /// Address of the HdRegistry deployed by hyperdrive.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub registry: Option<String>,
    /// Address of the HdAttestations registry (`hyperdrive attestations deploy`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub attestations: Option<String>,
}

/// `~/.hyperdrive/networks.toml`, or `$HD_NETWORKS_FILE`.
pub fn state_path() -> Result<PathBuf> {
    if let Ok(p) = std::env::var("HD_NETWORKS_FILE") {
        return Ok(PathBuf::from(p));
    }
    Ok(hd_solc::home()?.join("networks.toml"))
}

impl State {
    pub fn load() -> Result<State> {
        let p = state_path()?;
        match std::fs::read_to_string(&p) {
            Ok(t) => toml::from_str(&t).with_context(|| format!("parsing {}", p.display())),
            Err(_) => Ok(State::default()),
        }
    }

    pub fn save(&self) -> Result<()> {
        let p = state_path()?;
        if let Some(d) = p.parent() {
            std::fs::create_dir_all(d)?;
        }
        std::fs::write(&p, format!("# hyperdrive network state (written by `hyperdrive deploy`)\n{}", toml::to_string_pretty(self)?))?;
        Ok(())
    }
}

/// A network to talk to.
pub struct Net {
    /// Key in networks.toml and in deployment records: the name, or the URL.
    pub key: String,
    pub rpc: String,
    /// Voyager base URL, if the network has a public explorer.
    pub explorer: Option<&'static str>,
}

impl Net {
    pub fn resolve(spec: &str, state: &State) -> Result<Net> {
        if spec.starts_with("http://") || spec.starts_with("https://") {
            return Ok(Net { key: spec.to_string(), rpc: spec.to_string(), explorer: None });
        }
        let explorer = match spec {
            "mainnet" => Some("https://voyager.online"),
            "sepolia" => Some("https://sepolia.voyager.online"),
            _ => None,
        };
        let configured = state.networks.get(spec).and_then(|n| n.rpc.clone());
        let rpc = match (spec, configured) {
            (_, Some(r)) => r,
            ("devnet", None) => DEVNET_RPC.to_string(),
            (_, None) => bail!(
                "no RPC URL for network `{spec}`: pass --network <url>, or add it to {}:\n\n  [networks.{spec}]\n  rpc = \"https://...\"\n",
                state_path().map(|p| crate::ui::tilde(&p)).unwrap_or_default()
            ),
        };
        Ok(Net { key: spec.to_string(), rpc, explorer })
    }

    pub fn client(&self) -> Result<Client> {
        let url = Url::parse(&self.rpc).with_context(|| format!("bad RPC URL `{}`", self.rpc))?;
        Ok(Arc::new(JsonRpcClient::new(RetryTransport(HttpTransport::new(url)))))
    }

    pub fn link(&self, kind: &str, what: Felt) -> Option<String> {
        self.explorer.map(|e| format!("{e}/{kind}/{what:#066x}"))
    }

    pub fn is_local(&self) -> bool {
        self.rpc.contains("127.0.0.1") || self.rpc.contains("localhost")
    }
}

/// Where the signing account comes from.
pub struct AccountSpec<'a> {
    /// sncast account name, or `devnet` / `devnet:N` (a devnet predeployed account).
    pub account: Option<&'a str>,
    pub accounts_file: Option<&'a std::path::Path>,
    /// Encrypted keystore (password in STARKNET_KEYSTORE_PASSWORD).
    pub keystore: Option<&'a std::path::Path>,
    /// Name of an environment variable holding the private key.
    pub private_key_env: Option<&'a str>,
    /// Account address (with --keystore or --private-key-env).
    pub address: Option<&'a str>,
}

fn felt(s: &str) -> Result<Felt> {
    Felt::from_hex(s.trim()).map_err(|_| anyhow!("`{s}` is not a hex felt"))
}

/// sncast's name for a network in its accounts file.
fn sncast_network(chain_id: Felt) -> String {
    match starknet_rust::core::utils::parse_cairo_short_string(&chain_id).unwrap_or_default().as_str() {
        "SN_MAIN" => "alpha-mainnet".into(),
        "SN_SEPOLIA" => "alpha-sepolia".into(),
        other => other.to_string(),
    }
}

/// The signing account, and a description for output (never the key).
pub async fn account(spec: &AccountSpec<'_>, net: &Net, client: &Client, chain_id: Felt) -> Result<(Acct, String)> {
    let sources = [spec.account.is_some(), spec.keystore.is_some(), spec.private_key_env.is_some()].iter().filter(|b| **b).count();
    if sources != 1 {
        bail!("choose one account source: --account <name> (sncast accounts file, or `devnet`), --keystore <file>, or --private-key-env <VAR>; the last two also need --address");
    }
    let (key, address, what) = if let Some(name) = spec.account {
        if name == "devnet" || name.starts_with("devnet:") {
            let i: usize = name.strip_prefix("devnet:").map(str::parse).transpose().context("`devnet:N` takes an index")?.unwrap_or(0);
            let accs = devnet_accounts(&net.rpc)?;
            let a = accs.get(i).with_context(|| format!("devnet has {} predeployed accounts", accs.len()))?;
            (felt(&a.1)?, felt(&a.0)?, format!("devnet predeployed account #{i}"))
        } else {
            let path = match spec.accounts_file {
                Some(p) => p.to_path_buf(),
                None => dirs::home_dir().context("no home directory")?.join(".starknet_accounts/starknet_open_zeppelin_accounts.json"),
            };
            let text = std::fs::read_to_string(&path).with_context(|| format!("reading sncast accounts file {}", path.display()))?;
            let all: BTreeMap<String, BTreeMap<String, serde_json::Value>> = serde_json::from_str(&text)?;
            let net_name = sncast_network(chain_id);
            let found = all.get(&net_name).and_then(|m| m.get(name)).or_else(|| {
                let hits: Vec<_> = all.values().filter_map(|m| m.get(name)).collect();
                if hits.len() == 1 { Some(hits[0]) } else { None }
            });
            let a = found.with_context(|| format!("no account `{name}` for network {net_name} in {}", crate::ui::tilde(&path)))?;
            let key = a["private_key"].as_str().context("account has no private_key")?;
            let addr = a["address"].as_str().context("account has no address")?;
            (felt(key)?, felt(addr)?, format!("sncast account `{name}`"))
        }
    } else {
        let addr = felt(spec.address.context("--address is required with --keystore or --private-key-env")?)?;
        if let Some(ks) = spec.keystore {
            let pw = std::env::var("STARKNET_KEYSTORE_PASSWORD").context("set STARKNET_KEYSTORE_PASSWORD to the keystore's password")?;
            let k = SigningKey::from_keystore(ks, &pw).map_err(|e| anyhow!("cannot open keystore {}: {e}", ks.display()))?;
            (k.secret_scalar(), addr, format!("keystore {}", crate::ui::tilde(ks)))
        } else {
            let var = spec.private_key_env.unwrap_or_default();
            let v = std::env::var(var).with_context(|| format!("environment variable {var} is not set"))?;
            (felt(&v).map_err(|_| anyhow!("{var} does not hold a hex private key"))?, addr, format!("key from ${var}"))
        }
    };
    let signer = LocalWallet::from_signing_key(SigningKey::from_secret_scalar(key));
    let mut acct = SingleOwnerAccount::new(client.clone(), signer, address, chain_id, ExecutionEncoding::New);
    acct.set_block_id(BlockId::Tag(BlockTag::PreConfirmed));
    Ok((acct, format!("{address:#066x} ({what})")))
}

/// Devnet's predeployed accounts: (address, private key). These are test keys.
fn devnet_accounts(rpc: &str) -> Result<Vec<(String, String)>> {
    let req = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "devnet_getPredeployedAccounts", "params": {}});
    let mut resp = ureq::post(rpc)
        .header("Content-Type", "application/json")
        .send(serde_json::to_vec(&req)?)
        .with_context(|| format!("asking {rpc} for its predeployed accounts (is starknet-devnet running?)"))?;
    let v: serde_json::Value = serde_json::from_slice(&resp.body_mut().read_to_vec()?)?;
    let list = v["result"].as_array().with_context(|| format!("{rpc} is not a starknet-devnet (no devnet_getPredeployedAccounts)"))?;
    Ok(list
        .iter()
        .filter_map(|a| Some((a["address"].as_str()?.to_string(), a["private_key"].as_str()?.to_string())))
        .collect())
}

/// The network's chain id, failing with a hint when it is unreachable.
pub async fn call_chain_id(client: &Client, net: &Net) -> Result<Felt> {
    client.chain_id().await.map_err(|e| {
        let hint = if net.is_local() { " (is starknet-devnet running? start it with `starknet-devnet --seed 0`)" } else { "" };
        anyhow!("cannot reach {} at {}: {e}{hint}", net.key, net.rpc)
    })
}

/// Is `class_hash` declared on the network?
pub async fn declared(client: &Client, class_hash: Felt) -> Result<bool> {
    match client.get_class(BlockId::Tag(BlockTag::Latest), class_hash).await {
        Ok(_) => Ok(true),
        Err(ProviderError::StarknetError(StarknetError::ClassHashNotFound)) => Ok(false),
        Err(e) => Err(anyhow!("get_class: {e}")),
    }
}

/// Class hash deployed at `address`, or None.
pub async fn class_at(client: &Client, address: Felt) -> Result<Option<Felt>> {
    match client.get_class_hash_at(BlockId::Tag(BlockTag::Latest), address).await {
        Ok(h) => Ok(Some(h)),
        Err(ProviderError::StarknetError(StarknetError::ContractNotFound)) => Ok(None),
        Err(e) => Err(anyhow!("get_class_hash_at: {e}")),
    }
}

/// A read-only call.
pub async fn call(client: &Client, to: Felt, entry: &str, calldata: Vec<Felt>) -> std::result::Result<Vec<Felt>, ProviderError> {
    let selector = starknet_rust::core::utils::get_selector_from_name(entry).expect("ascii entry point name");
    client.call(FunctionCall { contract_address: to, entry_point_selector: selector, calldata }, BlockId::Tag(BlockTag::Latest)).await
}

/// Wait until a transaction is in a block; fail with its revert reason.
pub async fn wait(client: &Client, tx: Felt) -> Result<TransactionReceiptWithBlockInfo> {
    for _ in 0..600 {
        match client.get_transaction_receipt(tx).await {
            Ok(r) => {
                if let ExecutionResult::Reverted { reason } = r.receipt.execution_result() {
                    bail!("transaction {tx:#066x} reverted: {}", explain_revert(reason, &[]));
                }
                settle(client, tx).await;
                return Ok(r);
            }
            Err(ProviderError::StarknetError(StarknetError::TransactionHashNotFound)) => {}
            Err(e) => return Err(anyhow!("waiting for {tx:#066x}: {e}")),
        }
        tokio::time::sleep(Duration::from_millis(500)).await;
    }
    bail!("transaction {tx:#066x} was not accepted within 5 minutes")
}

/// Public RPC endpoints balance requests across nodes that can lag one
/// another by a block: a receipt seen on one node may be missing on the
/// next, which then reports a stale nonce or "contract not found". Wait
/// until the receipt shows up on three reads in a row, about a second
/// apart, so later requests very likely see the transaction's effects.
async fn settle(client: &Client, tx: Felt) {
    let mut seen = 1;
    for _ in 0..60 {
        if seen >= 3 {
            return;
        }
        tokio::time::sleep(Duration::from_millis(1000)).await;
        match client.get_transaction_receipt(tx).await {
            Ok(_) => seen += 1,
            Err(_) => seen = 0,
        }
    }
}

/// Run a send again while the node reports a stale nonce (a lagging node
/// behind a load balancer, see `settle`); up to about a minute.
pub async fn retry_stale<T, E: std::fmt::Debug, F, Fut>(mut send: F) -> std::result::Result<T, E>
where
    F: FnMut() -> Fut,
    Fut: std::future::Future<Output = std::result::Result<T, E>>,
{
    let mut tries = 0;
    loop {
        match send().await {
            Err(e) if tries < 20 && is_stale_nonce(&format!("{e:?}")) => {
                tries += 1;
                tokio::time::sleep(Duration::from_millis(3000)).await;
            }
            r => return r,
        }
    }
}

/// The RPC does not serve this method (JSON-RPC -32601).
pub fn method_unavailable(e: &str) -> bool {
    e.contains("-32601") || e.to_lowercase().contains("method is not available") || e.to_lowercase().contains("method not found")
}

fn is_stale_nonce(e: &str) -> bool {
    let l = e.to_lowercase();
    // A node that has not seen the previous declare yet reports the class
    // as missing, see `settle`.
    e.contains("InvalidTransactionNonce") || l.contains("invalid transaction nonce") || e.contains("ClassHashNotFound") || l.contains("is not declared")
}

/// The fee a receipt paid, as `0.0123 STRK`.
pub fn fee(r: &TransactionReceipt) -> String {
    let f = match r {
        TransactionReceipt::Invoke(r) => &r.actual_fee,
        TransactionReceipt::Declare(r) => &r.actual_fee,
        TransactionReceipt::Deploy(r) => &r.actual_fee,
        TransactionReceipt::DeployAccount(r) => &r.actual_fee,
        TransactionReceipt::L1Handler(r) => &r.actual_fee,
    };
    let unit = match f.unit {
        starknet_rust::core::types::PriceUnit::Wei => "ETH",
        starknet_rust::core::types::PriceUnit::Fri => "STRK",
    };
    format!("{} {unit}", decimals(f.amount))
}

/// An 18-decimal amount: `1234500000000000000` -> `1.2345`.
pub fn decimals(v: Felt) -> String {
    let s = format!("{:0>19}", v.to_biguint().to_string());
    let (int, frac) = s.split_at(s.len() - 18);
    let frac = frac.trim_end_matches('0');
    if frac.is_empty() { int.to_string() } else { format!("{int}.{frac}") }
}

/// The EVM revert data inside a Starknet error message (the felts after
/// `'hd_revert'`, as `[len, chunks...]`), if any.
pub fn revert_data(msg: &str) -> Option<Vec<u8>> {
    const MARK: &str = "0x68645f726576657274";
    let at = msg.find(MARK)?;
    // Felts print as `0x24 ('$')`: drop the short-string annotations, stop
    // at the end of the panic data.
    let mut felts_text = String::new();
    let mut it = msg[at + MARK.len()..].chars().peekable();
    while let Some(c) = it.next() {
        if c == '(' && it.peek() == Some(&'\'') {
            let mut prev = ' ';
            for d in it.by_ref() {
                if prev == '\'' && d == ')' {
                    break;
                }
                prev = d;
            }
        } else if c == ')' || c == ']' {
            break;
        } else {
            felts_text.push(c);
        }
    }
    let felts: Vec<Felt> = felts_text
        .split(|c: char| !c.is_ascii_hexdigit() && c != 'x')
        .filter(|t| t.starts_with("0x"))
        .filter_map(|t| Felt::from_hex(t).ok())
        .collect();
    hd_cairo::run::decode_bytes(&felts).ok()
}

/// A Starknet failure message, with an EVM revert decoded by the ABIs.
pub fn explain_revert(msg: &str, abis: &[&alloy_json_abi::JsonAbi]) -> String {
    if let Some(data) = revert_data(msg) {
        return crate::abi::fmt_revert(abis, &data, &crate::abi::Names::default());
    }
    if msg.contains("0x68645f696e76616c6964") {
        return "invalid (EVM INVALID opcode or failed assertion)".into();
    }
    if std::env::var("HD_DEBUG").is_ok() { eprintln!("{msg}"); }
    // Nested execution errors put the innermost (the reason) last.
    let n = msg.chars().count();
    if n <= 400 {
        return msg.to_string();
    }
    let tail: String = msg.chars().skip(n - 300).collect();
    format!("{}... {tail}", msg.chars().take(100).collect::<String>())
}

#[cfg(test)]
mod retry_tests {
    use super::*;

    #[test]
    fn transient_errors_are_retried_on_reads_only() {
        assert!(transient(JsonRpcMethod::GetClass, -32601, "the method starknet_getClass does not exist/is not available"));
        assert!(transient(JsonRpcMethod::GetTransactionReceipt, 19, "Temporary internal error. Please retry"));
        // drpc has no simulate: callers read -32601 there as "fall back to estimateFee".
        assert!(!transient(JsonRpcMethod::SimulateTransactions, -32601, "method not available"));
        assert!(!transient(JsonRpcMethod::Call, 40, "Contract error"));
        assert!(is_submit(JsonRpcMethod::AddDeclareTransaction));
        assert!(!is_submit(JsonRpcMethod::GetClass));
    }
}

/// What starknet-rust multiplies a gas estimate by for the transaction's bound.
const GAS_MARGIN: f64 = 1.5;

/// The margin that fits the network's gas limit for one transaction, when it
/// refused the default one ("Max gas amount is too high: GasAmount(1458729480),
/// maximum allowed gas amount: 1210000000", Sepolia 2026-12-15). None for other
/// errors, and when under 2% would be left over the estimate.
fn margin_within_limit(err: &str) -> Option<f64> {
    let number = |after: &str| -> Option<f64> {
        let t = &err[err.find(after)? + after.len()..];
        t[..t.find(|c: char| !c.is_ascii_digit()).unwrap_or(t.len())].parse().ok()
    };
    let asked = number("Max gas amount is too high: GasAmount(")?;
    let max = number("maximum allowed gas amount: ")?;
    let m = GAS_MARGIN * max / asked * 0.999;
    (m >= 1.02).then_some(m)
}

/// Send `calls` in one transaction. The gas bound is 1.5 times the estimate,
/// less when the network's limit for one transaction is lower.
pub async fn send_calls(
    acct: &Acct,
    calls: &[starknet_rust::core::types::Call],
) -> std::result::Result<starknet_rust::core::types::InvokeTransactionResult, starknet_rust::accounts::AccountError<<Acct as starknet_rust::accounts::Account>::SignError>> {
    use starknet_rust::accounts::Account;
    let r = retry_stale(|| async { acct.execute_v3(calls.to_vec()).send().await }).await;
    let Some(m) = r.as_ref().err().and_then(|e| margin_within_limit(&format!("{e:?}"))) else { return r };
    retry_stale(|| async { acct.execute_v3(calls.to_vec()).gas_estimate_multiplier(m).send().await }).await
}

#[cfg(test)]
mod tests {
    #[test]
    fn gas_margin_fits_the_network_limit() {
        let e = |g: u64| format!("Provider(StarknetError(UnexpectedError(\"Max gas amount is too high: GasAmount({g}), maximum allowed gas amount: 1210000000.\")))");
        // MarketCode.save(): 972,486,320 estimated, 1.5 times that asked.
        let m = super::margin_within_limit(&e(1_458_729_480)).unwrap();
        assert!(m > 1.2 && 972_486_320.0 * m < 1_210_000_000.0, "{m}");
        assert_eq!(super::margin_within_limit(&e(1_800_000_000)), None);
        assert_eq!(super::margin_within_limit("ValidationFailure(\"nonce\")"), None);
    }
}
