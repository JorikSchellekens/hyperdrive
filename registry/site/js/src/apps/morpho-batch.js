// Read batching through the deployed Multicall3 (registry slug "multicall3",
// found in the page config's `known` contracts). A BatchRunner is an ethers
// ContractRunner: the eth_calls its contracts make in one tick go out as one
// Multicall3.aggregate3 eth_call (allowFailure on every call), so a view that
// reads 30 values costs one RPC round trip per dependent step instead of 30.
//
// A call that fails inside the batch with no return data (no code at the
// target, or a native Starknet token, which an EVM staticcall may not reach)
// is sent again on its own, so the answer is the one a direct eth_call gives.
// A call that reverts with data rejects as a CALL_EXCEPTION carrying that
// data, so contract.interface decodes it as usual. Without a Multicall3 on
// the network, or when a whole batch fails, every call goes out directly.
//
// Used by the Morpho and Uniswap apps.
// TODO(common.js): move to apps/common.js as the shared read runner once the
// shared components land.

import { Contract, Interface, makeError, getAddress } from "ethers";
import { ethersOf, short } from "./common.js";

const MC = new Interface([
  "function aggregate3((address target, bool allowFailure, bytes callData)[] calls) payable returns ((bool success, bytes returnData)[] returnData)",
]);

// Calls per aggregate3. Each sub-call runs inside one starknet_call, whose
// step budget the RPC node caps; 24 keeps heavy views (quotes, IRM rates) inside it.
const MAX = 24;

/// The Multicall3 EVM address of this network, or null.
export function multicallAddress(env) {
  for (const [a, k] of Object.entries(env.cfg.known || {})) if (k && k.slug === "multicall3") return getAddress(a);
  return null;
}

export class BatchRunner {
  constructor(env, { max = MAX } = {}) {
    this.provider = ethersOf(env);
    this.mc = multicallAddress(env);
    this.max = max;
    this.queue = [];
    this.timer = null;
    // Counters for tests and the page's "reads" note: eth_calls sent and calls answered.
    this.stats = { rpc: 0, calls: 0, batches: 0, direct: 0 };
  }

  /// ContractRunner.call: queued and sent with the others of this tick.
  call(tx) {
    this.stats.calls++;
    if (!this.mc || (tx.value && BigInt(tx.value) > 0n) || !tx.to) return this.direct(tx);
    return new Promise((resolve, reject) => {
      this.queue.push({ tx, resolve, reject });
      if (!this.timer) this.timer = setTimeout(() => this.flush(), 0);
    });
  }

  direct(tx) {
    this.stats.rpc++;
    this.stats.direct++;
    return this.provider.call(tx);
  }

  flush() {
    this.timer = null;
    const q = this.queue.splice(0);
    for (let i = 0; i < q.length; i += this.max) this.send(q.slice(i, i + this.max));
  }

  async send(items) {
    if (items.length === 1) {
      const [{ tx, resolve, reject }] = items;
      return this.direct(tx).then(resolve, reject);
    }
    let res;
    try {
      this.stats.rpc++;
      this.stats.batches++;
      const data = MC.encodeFunctionData("aggregate3", [items.map(({ tx }) => [tx.to, true, tx.data || "0x"])]);
      res = MC.decodeFunctionResult("aggregate3", await this.provider.call({ to: this.mc, data }))[0];
    } catch (e) {
      // The batch itself failed (step limit, RPC error): every call on its own.
      for (const { tx, resolve, reject } of items) this.direct(tx).then(resolve, reject);
      return;
    }
    items.forEach(({ tx, resolve, reject }, i) => {
      const [ok, ret] = res[i];
      if (ok) resolve(ret);
      else if (ret === "0x") this.direct(tx).then(resolve, reject);
      else reject(makeError("execution reverted", "CALL_EXCEPTION", { action: "call", data: ret, reason: null, transaction: { to: tx.to, data: tx.data }, invocation: null, revert: null }));
    });
  }
}

/// The page's shared runner (one queue for every module of the page).
export function batchOf(env) {
  if (!env.batch) env.batch = new BatchRunner(env);
  return env.batch;
}

const ERC20 = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function balanceOf(address) view returns (uint256)",
  "function allowance(address owner, address spender) view returns (uint256)",
  "function approve(address spender, uint256 amount) returns (bool)",
];

/// tokenInfo of common.js with its three reads batched: { address, symbol, name, decimals, contract }.
/// TODO(common.js): tokenInfo there could take the batch runner.
export function tokenInfoB(env, address) {
  env.btokens ||= new Map();
  const key = address.toLowerCase();
  if (!env.btokens.has(key)) {
    const c = new Contract(address, ERC20, batchOf(env));
    const p = (async () => {
      const [symbol, name, decimals] = await Promise.all([c.symbol().catch(() => null), c.name().catch(() => null), c.decimals().catch(() => 18n)]);
      return { address: getAddress(address), symbol: symbol || short(address), name, decimals: Number(decimals), contract: c };
    })();
    env.btokens.set(key, p);
    p.catch(() => env.btokens.delete(key));
  }
  return env.btokens.get(key);
}
