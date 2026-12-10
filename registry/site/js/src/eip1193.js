// An EIP-1193 provider (window.ethereum interface) backed by a Starknet
// wallet and Starknet JSON-RPC, for hyperdrive contracts. Ethereum tooling
// (ethers v6 BrowserProvider, viem's custom transport) talks EVM JSON-RPC to
// it; it answers from Starknet the way the contracts see the chain:
//
// - eth_chainId: the Starknet chain id as a number (SN_SEPOLIA =
//   0x534e5f5345504f4c4941), because that is what `block.chainid` returns
//   inside a hyperdrive contract (SPEC "Calls"), so EIP-712 domains built
//   from it match the contract's.
// - Accounts: the connected Starknet account is seen as the low 160 bits of
//   its address, which is `msg.sender` in a contract built with the default
//   address mode (SPEC "Addresses: alias mode", ethereum_accounts = false).
// - Addresses: an EVM address is a contract's alias; HdRegistry
//   `resolve_with(alias, 3)` gives its Starknet address, `contract_alias_of`
//   maps back (else the low 160 bits).
// - eth_call: starknet_call of `__evm_call` with the EVM calldata; a revert
//   is a JSON-RPC error { code: 3, data: revert bytes }, as geth answers.
// - eth_sendTransaction: one wallet invoke of `__evm_call`; with value, an
//   `approve` of the registry's value token first and `__evm_call_value`
//   (SPEC "Value").
// - wallet_sendCalls (EIP-5792): several EVM calls as one wallet invoke,
//   executed atomically in order by the Starknet account (approvals plus
//   the action they allow); wallet_getCallsStatus answers from the receipt.
// - Logs: Starknet events of hyperdrive contracts are EVM logs: keys are the
//   topics as (high, low) u128 pairs, data is [len, 16-byte chunks] (HD0130).
// - Native tokens (STRK, ETH, USDC: an alias HdRegistry resolves with an
//   adapter class, registry/native): the ERC20 calls go to the token
//   itself. Reads (name, symbol, decimals, totalSupply, balanceOf,
//   allowance) are starknet_calls of its snake_case entry points with the
//   addresses mapped to Starknet addresses; approve, transfer and
//   transferFrom are wallet invokes of the token, so `approve(spender)`
//   lets that contract's Starknet address pull with transfer_from, which is
//   what the contract's adapter calls. Its Transfer and Approval events
//   become the EVM logs of the token's alias.
//
// Unsupported methods (README "EIP-1193 provider") answer error 4200.

import { bytesToBig, bigToBytes, checksum, fromHex, toHex } from "./abi.js";
import * as F from "./felt.js";
import { RpcError, errorText } from "./rpc.js";

const U128 = (1n << 128n) - 1n;
const LOW160 = (1n << 160n) - 1n;
// resolve_with modes (runtime/registry.cairo): claimed aliases count as
// unregistered (ACCOUNTS_LOW160) and contracts registered under the low 160
// bits of their Starknet address are found too (STARKNET_ALIASES).
const RESOLVE_MODE = 3n;

export const SEL = {
  call: F.snSelector("__evm_call"),
  transferEvent: F.snSelector("Transfer"),
  approvalEvent: F.snSelector("Approval"),
  callValue: F.snSelector("__evm_call_value"),
  resolveWith: F.snSelector("resolve_with"),
  contractAliasOf: F.snSelector("contract_alias_of"),
  valueToken: F.snSelector("value_token"),
  balanceOf: F.snSelector("balance_of"),
};

export class ProviderRpcError extends Error {
  constructor(code, message, data) {
    super(message);
    this.code = code;
    if (data !== undefined) this.data = data;
  }
}

// EVM topics of the ERC20 events a native token's events become.
const TOPIC_TRANSFER = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3efn;
const TOPIC_APPROVAL = 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925n;

/// ERC20 functions of a native token: 4-byte selector -> [name, Cairo entry
/// point, argument kinds ("a" address, "u" uint256), result ("u256", "u8", "str", "bool"), sends].
const NATIVE_FNS = new Map([
  [0x06fdde03, ["name", "name", "", "str", false]],
  [0x95d89b41, ["symbol", "symbol", "", "str", false]],
  [0x313ce567, ["decimals", "decimals", "", "u8", false]],
  [0x18160ddd, ["totalSupply", "total_supply", "", "u256", false]],
  [0x70a08231, ["balanceOf", "balance_of", "a", "u256", false]],
  [0xdd62ed3e, ["allowance", "allowance", "aa", "u256", false]],
  [0xa9059cbb, ["transfer", "transfer", "au", "bool", true]],
  [0x095ea7b3, ["approve", "approve", "au", "bool", true]],
  [0x23b872dd, ["transferFrom", "transfer_from", "aau", "bool", true]],
]);

/// A Cairo string result: a ByteArray ([full words, 31-byte words..., pending
/// word, pending length]) or a felt252 short string.
export function cairoString(felts) {
  const f = felts.map(BigInt);
  const bytes = [];
  const push = (v, n) => { for (let i = n - 1; i >= 0; i--) bytes.push(Number((v >> BigInt(8 * i)) & 0xffn)); };
  if (f.length >= 3 && f.length === Number(f[0]) + 3 && f[f.length - 1] < 31n) {
    for (let i = 0; i < Number(f[0]); i++) push(f[1 + i], 31);
    push(f[f.length - 2], Number(f[f.length - 1]));
  } else if (f.length === 1) {
    let v = f[0], n = 0;
    while (v >> BigInt(8 * n)) n++;
    push(f[0], n);
  } else {
    throw new Error("not a Cairo string");
  }
  return Uint8Array.from(bytes);
}

/// ABI encoding of one dynamic `string`/`bytes` result.
function abiBytes(b) {
  const out = new Uint8Array(64 + Math.ceil(b.length / 32) * 32);
  out[31] = 0x20;
  out.set(bigToBytes(BigInt(b.length), 32), 32);
  out.set(b, 64);
  return out;
}

const word = (v) => bigToBytes(BigInt(v), 32);

const unsupported = (m, why) => new ProviderRpcError(4200, `${m} is not supported by the hyperdrive Starknet provider${why ? ": " + why : ""}`);

export const qty = (v) => "0x" + BigInt(v).toString(16);
const hash32 = (v) => "0x" + BigInt(v).toString(16).padStart(64, "0");
const topicHex = (b) => toHex(b);
export const low160 = (a) => BigInt(a) & LOW160;
const addrOut = (v) => checksum(BigInt(v));

/// Block tag or number of an EVM request -> Starknet block id.
export function blockId(tag) {
  if (tag === undefined || tag === null || tag === "latest" || tag === "safe" || tag === "finalized") return "latest";
  if (tag === "pending") return "pre_confirmed";
  if (tag === "earliest") return { block_number: 0 };
  if (typeof tag === "object" && tag.blockHash) return { block_hash: tag.blockHash };
  if (typeof tag === "object" && tag.blockNumber !== undefined) return { block_number: Number(BigInt(tag.blockNumber)) };
  return { block_number: Number(BigInt(tag)) };
}

/// The EVM log of a Starknet event, or null when the event is not in
/// hyperdrive's EVM layout (HD0130): keys are (high, low) u128 pairs, data
/// is [len, 16-byte chunks] with exactly ceil(len / 16) chunks.
export function eventToLog(ev, address) {
  const keys = ev.keys.map(BigInt);
  const data = ev.data.map(BigInt);
  if (keys.length % 2 || keys.length > 8 || keys.some((k) => k > U128)) return null;
  if (!data.length) return null;
  const len = data[0];
  if (len > 1n << 32n || data.length !== 1 + Math.ceil(Number(len) / 16) || data.slice(1).some((c) => c > U128)) return null;
  let bytes;
  try {
    bytes = F.decodeBytes(data);
  } catch (e) {
    return null;
  }
  return { address: addrOut(address), topics: F.topicsOf(keys).map(topicHex), data: toHex(bytes) };
}

/// The EVM view of an account's invoke calldata ([n, (to, selector, len, data...)...]):
/// the last `__evm_call` / `__evm_call_value` call, else the last call.
export function parseInvoke(calldata) {
  const cd = calldata.map(BigInt);
  const n = Number(cd[0] ?? 0n);
  const calls = [];
  let i = 1;
  for (let k = 0; k < n && i + 2 < cd.length; k++) {
    const to = cd[i], sel = cd[i + 1], len = Number(cd[i + 2]);
    calls.push({ to, selector: sel, data: cd.slice(i + 3, i + 3 + len) });
    i += 3 + len;
  }
  if (!calls.length || i !== cd.length) return null;
  const evm = [...calls].reverse().find((c) => c.selector === BigInt(SEL.call) || c.selector === BigInt(SEL.callValue));
  if (!evm) return { to: calls[calls.length - 1].to, data: "0x", value: 0n, calls };
  const spanLen = Number(evm.data[0]);
  let bytes = new Uint8Array();
  try {
    bytes = F.decodeBytes(evm.data.slice(1, 1 + spanLen));
  } catch (e) { /* keep empty */ }
  let value = 0n;
  if (evm.selector === BigInt(SEL.callValue)) value = (evm.data[1 + spanLen] ?? 0n) + ((evm.data[2 + spanLen] ?? 0n) << 128n);
  return { to: evm.to, data: toHex(bytes), value, calls };
}

/// The node's "Contract not found" (Starknet RPC error 20): an account that
/// is not deployed yet.
function notDeployed(e) {
  return !!e && (e.code === 20 || /contract not found/i.test(String((e && e.message) || e)));
}

export class StarknetEip1193 {
  /// opts: { rpc: Rpc (call, batch), registry, chainId (hex), valueToken?,
  ///   requestSigner?: async () => signer, logRange?: blocks per getEvents window }
  /// A signer is { address, chainId, execute(calls) -> tx hash } (wallet.js, devsigner.js).
  constructor(opts) {
    this.rpc = opts.rpc;
    this.registry = opts.registry ? BigInt(opts.registry) : null;
    this.chainId = BigInt(opts.chainId);
    this.valueTokenHint = opts.valueToken ? BigInt(opts.valueToken) : null;
    this.requestSigner = opts.requestSigner || null;
    this.logRange = opts.logRange || 100000;
    this.signer = null;
    this.cache = new Map();
    this.sent = new Map();
    this.listeners = new Map();
    this.isHyperdrive = true;
  }

  // ---------------------------------------------------------- EIP-1193 surface

  on(ev, fn) {
    if (!this.listeners.has(ev)) this.listeners.set(ev, new Set());
    this.listeners.get(ev).add(fn);
    return this;
  }

  removeListener(ev, fn) {
    this.listeners.get(ev)?.delete(fn);
    return this;
  }

  off(ev, fn) {
    return this.removeListener(ev, fn);
  }

  emit(ev, ...args) {
    for (const fn of this.listeners.get(ev) || []) {
      try {
        fn(...args);
      } catch (e) { /* a listener's failure is its own */ }
    }
  }

  /// Use a Starknet signer (or null to disconnect). Emits accountsChanged.
  setSigner(signer) {
    const before = this.account();
    this.signer = signer;
    if (signer) signer.onchange = () => this.emit("accountsChanged", this.accountsList());
    const after = this.account();
    if (before !== after) this.emit("accountsChanged", this.accountsList());
  }

  account() {
    return this.signer ? addrOut(low160(this.signer.address)) : null;
  }

  accountsList() {
    const a = this.account();
    return a ? [a.toLowerCase()] : [];
  }

  async request({ method, params = [] }) {
    try {
      return await this.dispatch(method, params);
    } catch (e) {
      if (e instanceof ProviderRpcError) throw e;
      const err = new ProviderRpcError(e.code === 4001 ? 4001 : -32603, e.message || String(e));
      err.cause = e;
      throw err;
    }
  }

  async dispatch(method, p) {
    switch (method) {
      case "eth_chainId": return qty(this.chainId);
      case "net_version": return this.chainId.toString();
      case "web3_clientVersion": return "hyperdrive-starknet-eip1193/0.1";
      case "eth_accounts": return this.accountsList();
      case "eth_coinbase": return this.accountsList()[0] || null;
      case "eth_requestAccounts": {
        if (!this.signer) {
          if (!this.requestSigner) throw new ProviderRpcError(4001, "no Starknet wallet connected");
          const s = await this.requestSigner();
          if (!s) throw new ProviderRpcError(4001, "the user did not connect a wallet");
          this.setSigner(s);
          this.emit("connect", { chainId: qty(this.chainId) });
        }
        return this.accountsList();
      }
      case "wallet_switchEthereumChain": {
        if (BigInt(p[0]?.chainId ?? -1) === this.chainId) return null;
        throw new ProviderRpcError(4902, `this provider serves only chain ${qty(this.chainId)}`);
      }
      case "eth_blockNumber": return qty(await this.rpc.call("starknet_blockNumber", []));
      case "eth_call": return this.ethCall(p[0], p[1]);
      case "eth_estimateGas": return this.estimateGas(p[0]);
      case "eth_sendTransaction": return this.sendTransaction(p[0]);
      case "wallet_getCapabilities": return { [qty(this.chainId)]: { atomic: { status: "supported" } } };
      case "wallet_sendCalls": return this.sendCalls(p[0] || {});
      case "wallet_getCallsStatus": return this.callsStatus(p[0]);
      case "eth_getTransactionByHash": return this.getTransaction(p[0]);
      case "eth_getTransactionReceipt": return this.getReceipt(p[0]);
      case "eth_getLogs": return this.getLogs(p[0] || {});
      case "eth_getBalance": return this.getBalance(p[0], p[1]);
      case "eth_getCode": return this.getCode(p[0], p[1]);
      case "eth_getTransactionCount": return this.getNonce(p[0], p[1]);
      case "eth_getBlockByNumber": return this.getBlock(blockId(p[0]), p[1]);
      case "eth_getBlockByHash": return this.getBlock({ block_hash: p[0] }, p[1]);
      case "eth_gasPrice": return this.gasPrice();
      case "eth_maxPriorityFeePerGas": return "0x0";
      case "eth_sign":
      case "personal_sign":
      case "eth_signTypedData":
      case "eth_signTypedData_v3":
      case "eth_signTypedData_v4":
        throw unsupported(method, "a Starknet account cannot make a secp256k1 signature, and contracts see it as its low 160 bits, which no Ethereum key controls");
      case "eth_getStorageAt":
        throw unsupported(method, "hyperdrive stores mapping slots under Poseidon hashes (HD0123), so EVM slot numbers do not apply");
      case "eth_sendRawTransaction":
        throw unsupported(method, "Starknet transactions are signed by the account contract; use eth_sendTransaction");
      default:
        throw unsupported(method);
    }
  }

  // ---------------------------------------------------------- addresses

  async starkCall(to, selector, calldata, block = "latest") {
    return (await this.rpc.call("starknet_call", [{ contract_address: F.hex64(to), entry_point_selector: selector, calldata: calldata.map(F.hex) }, block])).map(BigInt);
  }

  /// Where an EVM address lives on Starknet: { sn, contract, account }.
  /// null for an address that is neither the connected account nor registered.
  async resolve(evm) {
    const a = low160(evm);
    if (this.signer && a === low160(this.signer.address)) return { sn: BigInt(this.signer.address), contract: false, account: true };
    const key = "r" + a;
    if (this.cache.has(key)) return this.cache.get(key);
    if (this.registry === null) return null;
    const p = this.starkCall(this.registry, SEL.resolveWith, [a & U128, a >> 128n, RESOLVE_MODE]).then((r) => (r[0] === 0n ? null : { sn: r[0], contract: r[1] === 1n, account: false, native: (r[2] ?? 0n) !== 0n }));
    this.cache.set(key, p);
    p.then((v) => { if (!v) this.cache.delete(key); }, () => this.cache.delete(key));
    return p;
  }

  /// The EVM address a Starknet address has inside a contract: its contract
  /// alias, else its low 160 bits. { evm, contract }.
  async aliasOf(sn) {
    const key = "a" + BigInt(sn);
    if (this.cache.has(key)) return this.cache.get(key);
    const p = (this.registry === null ? Promise.resolve([0n, 0n]) : this.starkCall(this.registry, SEL.contractAliasOf, [BigInt(sn)]))
      .then((r) => {
        const v = r[0] + (r[1] << 128n);
        return v === 0n ? { evm: low160(sn), contract: false } : { evm: v, contract: true };
      });
    this.cache.set(key, p);
    p.catch(() => this.cache.delete(key));
    return p;
  }

  async valueToken() {
    if (!this.cache.has("vt")) {
      const p = (this.registry === null ? Promise.resolve([0n]) : this.starkCall(this.registry, SEL.valueToken, []))
        .then((r) => (r[0] !== 0n ? r[0] : this.valueTokenHint));
      this.cache.set("vt", p);
      p.catch(() => this.cache.delete("vt"));
    }
    return this.cache.get("vt");
  }

  // ---------------------------------------------------------- calls

  revertError(e) {
    const text = errorText(e);
    const data = F.revertData(text);
    if (data) return new ProviderRpcError(3, "execution reverted", toHex(data));
    if (F.isInvalid(text)) return new ProviderRpcError(3, "execution reverted: invalid opcode", "0x");
    return new ProviderRpcError(-32603, e.message || text, e instanceof RpcError ? e.data : undefined);
  }

  async target(tx) {
    if (!tx || !tx.to) throw unsupported("contract creation", "deploy with `hyperdrive deploy`");
    return this.resolve(tx.to);
  }

  async ethCall(tx, block) {
    if (tx.value && BigInt(tx.value) > 0n) throw unsupported("eth_call with value", "a Starknet call cannot carry the value token's transfer");
    const t = await this.target(tx);
    // An address without code: the call succeeds with no data, as on the EVM.
    if (!t || !t.contract) return "0x";
    const data = fromHex(tx.data || tx.input || "0x");
    if (t.native) return this.nativeCall(t.sn, data, blockId(block));
    try {
      const r = await this.starkCall(t.sn, SEL.call, F.evmCalldata(data), blockId(block));
      return toHex(F.evmResult(r));
    } catch (e) {
      throw this.revertError(e);
    }
  }

  // ---------------------------------------------------------- native tokens

  /// The Starknet address an address argument of a native token call names:
  /// the connected account, a registered contract or claimed account, else
  /// (reads only) the address's own number. A send to an address with no
  /// known Starknet address fails here, as the adapter fails closed
  /// (rt::adapter::arg_address): the tokens would be lost.
  async snOf(evm, strict) {
    const r = await this.resolve(evm);
    if (r) return r.sn;
    if (strict) throw new ProviderRpcError(-32602, `${addrOut(low160(evm))} has no known Starknet address (an account other than the connected one); tokens sent to it would be lost`);
    return low160(evm);
  }

  /// ERC20 call `data` on native token `sn`: the decoded function, its Cairo
  /// entry point and Cairo calldata.
  async nativeArgs(sn, data, sends) {
    const sel = data.length >= 4 ? Number(bytesToBig(data.subarray(0, 4))) : -1;
    const fn = NATIVE_FNS.get(sel);
    if (!fn || fn[4] !== sends) return null;
    const [name, entry, kinds, ret] = fn;
    if (data.length < 4 + 32 * kinds.length) throw new ProviderRpcError(3, "execution reverted", "0x");
    const args = [];
    for (let k = 0; k < kinds.length; k++) {
      const w = bytesToBig(data.subarray(4 + 32 * k, 36 + 32 * k));
      if (kinds[k] === "a") {
        if (w > LOW160) throw new ProviderRpcError(3, "execution reverted", "0x");
        args.push(await this.snOf(w, sends));
      } else {
        args.push(w & U128, w >> 128n);
      }
    }
    return { name, entry, args, ret };
  }

  /// eth_call of an ERC20 read on a native token, answered by the token.
  async nativeCall(sn, data, block) {
    const c = await this.nativeArgs(sn, data, false);
    // Not a read this provider maps (or a send simulated with eth_call): no data, as a revert.
    if (!c) throw new ProviderRpcError(3, "execution reverted", "0x");
    let r;
    try {
      r = await this.starkCall(sn, F.snSelector(c.entry), c.args, block);
    } catch (e) {
      throw this.revertError(e);
    }
    if (c.ret === "str") return toHex(abiBytes(cairoString(r)));
    if (c.ret === "u256") return toHex(word(r[0] + ((r[1] ?? 0n) << 128n)));
    return toHex(word(r[0] ?? 0n));
  }

  /// The EVM log of a native token's Transfer or Approval event (keys
  /// [selector, from, to] with data [low, high], or the older layout with
  /// everything in data), with addresses as contracts see them; else null.
  async nativeLog(ev, tokenEvm) {
    const keys = ev.keys.map(BigInt);
    const data = ev.data.map(BigInt);
    const topic = keys[0] === BigInt(SEL.transferEvent) ? TOPIC_TRANSFER : keys[0] === BigInt(SEL.approvalEvent) ? TOPIC_APPROVAL : null;
    if (topic === null) return null;
    let a, b, v;
    if (keys.length === 3 && data.length === 2) [a, b, v] = [keys[1], keys[2], data[0] + (data[1] << 128n)];
    else if (keys.length === 1 && data.length === 4) [a, b, v] = [data[0], data[1], data[2] + (data[3] << 128n)];
    else return null;
    const [ea, eb] = await Promise.all([this.aliasOf(a), this.aliasOf(b)]);
    return { address: addrOut(tokenEvm), topics: [topic, ea.evm, eb.evm].map(hash32), data: toHex(word(v)) };
  }

  /// The Starknet calls of an EVM transaction.
  async callsOf(tx) {
    const t = await this.target(tx);
    if (!t) throw new ProviderRpcError(-32602, `no contract is registered under ${tx.to} in HdRegistry`);
    if (!t.contract) throw new ProviderRpcError(-32602, `${tx.to} is an account; sending value to accounts is not supported`);
    const data = fromHex(tx.data || tx.input || "0x");
    const value = tx.value ? BigInt(tx.value) : 0n;
    const to = F.hex64(t.sn);
    if (t.native) {
      if (value > 0n) throw new ProviderRpcError(-32602, `${tx.to} is a native Starknet token; it takes no value`);
      const c = await this.nativeArgs(t.sn, data, true);
      if (!c) throw new ProviderRpcError(-32602, `${tx.to} is a native Starknet token: only approve, transfer and transferFrom can be sent`);
      return [{ contract_address: to, entry_point: c.entry, calldata: c.args.map(F.hex) }];
    }
    if (value > 0n) {
      const token = await this.valueToken();
      if (!token) throw new ProviderRpcError(-32602, "the network's HdRegistry has no value token, so transactions cannot carry value");
      const lo = value & U128, hi = value >> 128n;
      return [
        { contract_address: F.hex64(token), entry_point: "approve", calldata: [t.sn, lo, hi].map(F.hex) },
        { contract_address: to, entry_point: "__evm_call_value", calldata: [...F.evmCalldata(data), lo, hi].map(F.hex) },
      ];
    }
    return [{ contract_address: to, entry_point: "__evm_call", calldata: F.evmCalldata(data).map(F.hex) }];
  }

  requireSigner(tx) {
    if (!this.signer) throw new ProviderRpcError(4100, "connect a Starknet wallet first (eth_requestAccounts)");
    if (tx && tx.from && low160(tx.from) !== low160(this.signer.address)) throw new ProviderRpcError(4100, `from ${tx.from} is not the connected account ${this.account()}`);
    if (this.signer.chainId && BigInt(this.signer.chainId) !== this.chainId) throw new ProviderRpcError(4901, "the wallet is on another Starknet network");
    return this.signer;
  }

  async nonceOf(sn) {
    try {
      return BigInt(await this.rpc.call("starknet_getNonce", ["pre_confirmed", F.hex64(sn)]));
    } catch (e) {
      return BigInt(await this.rpc.call("starknet_getNonce", ["latest", F.hex64(sn)]));
    }
  }

  /// starknet_estimateFee of the transaction (SKIP_VALIDATE, no signature).
  /// Returns the L2 gas it consumes: Starknet L2 gas, a different unit from EVM gas.
  async estimateGas(tx) {
    if (!this.signer) {
      // No account to estimate for: check the call does not revert, and
      // report 0 (README: the number is not EVM gas in any case).
      await this.ethCall({ ...tx, value: undefined });
      return "0x0";
    }
    return qty(await this.estimateCalls(await this.callsOf(tx)));
  }

  /// starknet_estimateFee of one invoke of `calls`: the L2 gas it consumes.
  /// A revert of any call is error 3, as eth_call reports it.
  async estimateCalls(calls) {
    const s = this.signer;
    let nonce;
    try {
      nonce = await this.nonceOf(s.address);
    } catch (e) {
      // A new account is not deployed until its first transaction, and the
      // node answers "Contract not found" (error 20) for its nonce. The
      // wallet deploys it with this transaction and estimates the fee itself,
      // so skip the check here rather than refuse to send.
      if (notDeployed(e)) return 0n;
      throw e;
    }
    const exec = [F.hex(calls.length)];
    for (const c of calls) exec.push(c.contract_address, F.snSelector(c.entry_point), F.hex(c.calldata.length), ...c.calldata);
    const zero = { max_amount: "0x0", max_price_per_unit: "0x0" };
    const stx = {
      type: "INVOKE", version: "0x100000000000000000000000000000003", sender_address: F.hex64(s.address), calldata: exec, signature: [], nonce: qty(nonce),
      resource_bounds: { l1_gas: zero, l2_gas: zero, l1_data_gas: zero }, tip: "0x0", paymaster_data: [], account_deployment_data: [],
      nonce_data_availability_mode: "L1", fee_data_availability_mode: "L1",
    };
    try {
      const r = await this.rpc.call("starknet_estimateFee", [[stx], ["SKIP_VALIDATE"], "latest"]);
      return BigInt(r[0].l2_gas_consumed ?? 0);
    } catch (e) {
      throw this.revertError(e);
    }
  }

  async sendTransaction(tx) {
    const s = this.requireSigner(tx);
    const calls = await this.callsOf(tx);
    let nonce = 0n;
    try {
      nonce = await this.nonceOf(s.address);
    } catch (e) { /* only used to answer eth_getTransactionByHash early */ }
    const raw = await s.execute(calls);
    const hash = hash32(raw);
    this.sent.set(hash, { from: this.account(), to: addrOut(low160(tx.to)), data: tx.data || tx.input || "0x", value: tx.value ? BigInt(tx.value) : 0n, nonce, gas: tx.gas ? BigInt(tx.gas) : 0n });
    return hash;
  }

  /// EIP-5792 wallet_sendCalls: every call in ONE Starknet invoke (a
  /// Starknet account executes its calls atomically, in order), so approvals
  /// and the action they allow land together or not at all. Each EVM call
  /// becomes the Starknet calls eth_sendTransaction would send (`__evm_call`,
  /// value token approve + `__evm_call_value`, or a native token's entry
  /// point). The invoke is checked with starknet_estimateFee first: a revert
  /// of any call is error 3 before the wallet opens. The id is the Starknet
  /// transaction hash (also usable with eth_getTransactionReceipt).
  async sendCalls(req) {
    const s = this.requireSigner(req);
    if (req.chainId !== undefined && BigInt(req.chainId) !== this.chainId) throw new ProviderRpcError(5710, `this provider serves only chain ${qty(this.chainId)}`);
    for (const [k, c] of Object.entries(req.capabilities || {})) {
      if (!(c && c.optional)) throw new ProviderRpcError(5700, `capability ${k} is not supported`);
    }
    if (!Array.isArray(req.calls) || !req.calls.length) throw new ProviderRpcError(-32602, "wallet_sendCalls: calls must be a non-empty array");
    const calls = [];
    for (const c of req.calls) calls.push(...(await this.callsOf(c)));
    await this.estimateCalls(calls);
    let nonce = 0n;
    try {
      nonce = await this.nonceOf(s.address);
    } catch (e) { /* only used to answer eth_getTransactionByHash early */ }
    const hash = hash32(await s.execute(calls));
    const last = req.calls[req.calls.length - 1];
    this.sent.set(hash, { from: this.account(), to: addrOut(low160(last.to)), data: last.data || "0x", value: last.value ? BigInt(last.value) : 0n, nonce, gas: 0n });
    return { id: hash };
  }

  /// EIP-5792 wallet_getCallsStatus of a wallet_sendCalls id: 100 pending,
  /// 200 confirmed, 500 reverted (atomic: nothing of it applied).
  async callsStatus(id) {
    const hash = hash32(id);
    const rc = await this.getReceipt(hash);
    const base = { version: "2.0.0", id: hash, chainId: qty(this.chainId), atomic: true };
    if (!rc) return { ...base, status: 100 };
    return {
      ...base, status: rc.status === "0x1" ? 200 : 500,
      receipts: [{ logs: rc.logs.map((l) => ({ address: l.address, data: l.data, topics: l.topics })), status: rc.status, blockHash: rc.blockHash, blockNumber: rc.blockNumber, gasUsed: rc.gasUsed, transactionHash: hash }],
    };
  }

  // ---------------------------------------------------------- transactions

  txView(hash, t, block) {
    return {
      hash, from: t.from, to: t.to, input: t.data, value: qty(t.value), nonce: qty(t.nonce), gas: qty(t.gas || 0n),
      gasPrice: "0x0", type: "0x0", chainId: qty(this.chainId),
      blockHash: block ? block.hash : null, blockNumber: block ? qty(block.number) : null, transactionIndex: block ? qty(block.index) : null,
      // Starknet signatures are not secp256k1: a placeholder so EVM tooling can parse the object.
      v: "0x1b", r: hash32(1), s: hash32(1),
    };
  }

  async starkTx(hash) {
    const [tx, rc] = await this.rpc.batch([["starknet_getTransactionByHash", [hash]], ["starknet_getTransactionReceipt", [hash]]]);
    return { tx: tx instanceof Error ? null : tx, rc: rc instanceof Error ? null : rc };
  }

  async txIndex(blockHash, hash) {
    const key = "b" + blockHash;
    if (!this.cache.has(key)) {
      const p = this.rpc.call("starknet_getBlockWithTxHashes", [{ block_hash: blockHash }]).then((b) => b.transactions.map((h) => BigInt(h)));
      this.cache.set(key, p);
      p.catch(() => this.cache.delete(key));
    }
    const i = (await this.cache.get(key)).indexOf(BigInt(hash));
    return i < 0 ? 0 : i;
  }

  async evmTx(hash, tx) {
    const sender = tx.sender_address ? BigInt(tx.sender_address) : 0n;
    const inv = parseInvoke(tx.calldata || []) || { to: null, data: "0x", value: 0n };
    const to = inv.to === null ? null : addrOut((await this.aliasOf(inv.to)).evm);
    const gas = tx.resource_bounds?.l2_gas ? BigInt(tx.resource_bounds.l2_gas.max_amount) : 0n;
    return { from: addrOut(low160(sender)), to, data: inv.data, value: inv.value, nonce: BigInt(tx.nonce ?? 0), gas };
  }

  async getTransaction(h) {
    const hash = hash32(h);
    const { tx, rc } = await this.starkTx(hash);
    if (!tx) {
      const mine = this.sent.get(hash);
      return mine ? this.txView(hash, mine, null) : null;
    }
    const t = await this.evmTx(hash, tx);
    let block = null;
    if (rc && rc.block_hash) block = { hash: hash32(rc.block_hash), number: BigInt(rc.block_number), index: await this.txIndex(rc.block_hash, hash) };
    return this.txView(hash, t, block);
  }

  async getReceipt(h) {
    const hash = hash32(h);
    const { tx, rc } = await this.starkTx(hash);
    // Pre-confirmed transactions have no block hash yet: not a receipt for EVM tooling.
    if (!rc || !rc.block_hash || !tx) return null;
    const t = await this.evmTx(hash, tx);
    const index = await this.txIndex(rc.block_hash, hash);
    const blockHash = hash32(rc.block_hash);
    const logs = [];
    const evs = rc.events || [];
    for (let i = 0; i < evs.length; i++) {
      const a = await this.aliasOf(evs[i].from_address);
      if (!a.contract) continue;
      const l = eventToLog(evs[i], a.evm) || (await this.nativeLog(evs[i], a.evm));
      if (!l) continue;
      logs.push({ ...l, blockHash, blockNumber: qty(rc.block_number), transactionHash: hash, transactionIndex: qty(index), logIndex: qty(i), removed: false });
    }
    const l2 = BigInt(rc.execution_resources?.l2_gas ?? 0);
    const fee = BigInt(rc.actual_fee?.amount ?? 0);
    return {
      transactionHash: hash, transactionIndex: qty(index), blockHash, blockNumber: qty(rc.block_number),
      from: t.from, to: t.to, contractAddress: null,
      // Starknet L2 gas and the fee per L2 gas (actual fee / L2 gas, in the fee's unit: WEI or FRI).
      gasUsed: qty(l2), cumulativeGasUsed: qty(l2), effectiveGasPrice: qty(l2 ? fee / l2 : 0n),
      status: rc.execution_status === "SUCCEEDED" ? "0x1" : "0x0", type: "0x0",
      logs, logsBloom: "0x" + "00".repeat(256),
      revertReason: rc.revert_reason,
    };
  }

  // ---------------------------------------------------------- logs

  async getLogs(f) {
    const head = await this.rpc.call("starknet_blockNumber", []);
    const num = (t, dflt) => {
      if (t === undefined || t === null || t === "latest" || t === "safe" || t === "finalized" || t === "pending") return dflt;
      if (t === "earliest") return 0;
      return Number(BigInt(t));
    };
    let from, to, blockHash = null;
    if (f.blockHash) {
      const b = await this.rpc.call("starknet_getBlockWithTxHashes", [{ block_hash: f.blockHash }]);
      from = to = b.block_number;
      blockHash = f.blockHash;
    } else {
      from = num(f.fromBlock, head);
      to = Math.min(num(f.toBlock, head), head);
    }
    if (from > to) return [];
    const topics = (f.topics || []).slice(0, 4).map((t) => (t === null || t === undefined ? null : (Array.isArray(t) ? t : [t]).map((x) => BigInt(x))));
    while (topics.length && topics[topics.length - 1] === null) topics.pop();
    const keys = [];
    for (const t of topics) {
      if (t === null) keys.push([], []);
      else keys.push([...new Set(t.map((v) => F.hex(v >> 128n)))], [...new Set(t.map((v) => F.hex(v & U128)))]);
    }
    let targets = [{ sn: null, native: false }];
    if (f.address) {
      const list = Array.isArray(f.address) ? f.address : [f.address];
      targets = [];
      for (const a of list) {
        const r = await this.resolve(a);
        if (r && r.contract) targets.push(r);
      }
      if (!targets.length) return [];
    }
    // A native token's events are filtered by their Starknet name, then by
    // the EVM topics once converted.
    const t0 = topics[0] || [TOPIC_TRANSFER, TOPIC_APPROVAL];
    const nativeKeys = [[...(t0.includes(TOPIC_TRANSFER) ? [SEL.transferEvent] : []), ...(t0.includes(TOPIC_APPROVAL) ? [SEL.approvalEvent] : [])]];
    const out = [];
    for (const t of targets) {
      if (t.native && !nativeKeys[0].length) continue;
      const evs = await this.events(t.sn, t.native ? nativeKeys : keys, from, to);
      for (const ev of evs) {
        if (blockHash && BigInt(ev.block_hash) !== BigInt(blockHash)) continue;
        if (!ev.block_hash) continue;
        const a = await this.aliasOf(ev.from_address);
        if (!a.contract) continue;
        const l = t.native ? await this.nativeLog(ev, a.evm) : eventToLog(ev, a.evm);
        if (!l) continue;
        // Exact topic match: the keys filter matches high and low halves separately.
        if (topics.some((t, i) => t !== null && !(l.topics[i] !== undefined && t.includes(BigInt(l.topics[i]))))) continue;
        out.push({ ...l, blockHash: hash32(ev.block_hash), blockNumber: qty(ev.block_number), transactionHash: hash32(ev.transaction_hash),
          transactionIndex: qty(ev.transaction_index ?? 0), logIndex: qty(ev.event_index ?? 0), removed: false });
      }
    }
    return out;
  }

  /// starknet_getEvents over [from, to] in windows of logRange blocks (a
  /// window the endpoint refuses is split in two), following continuation tokens.
  async events(sn, keys, from, to) {
    const out = [];
    const run = async (a, b, depth) => {
      const filter = { from_block: { block_number: a }, to_block: { block_number: b }, chunk_size: 100 };
      if (sn !== null) filter.address = F.hex64(sn);
      if (keys.length) filter.keys = keys;
      const got = [];
      let token;
      try {
        do {
          const r = await this.rpc.call("starknet_getEvents", [token ? { ...filter, continuation_token: token } : filter]);
          got.push(...r.events);
          token = r.continuation_token;
        } while (token);
      } catch (e) {
        if (depth < 12 && b > a) {
          const m = Math.floor((a + b) / 2);
          await run(a, m, depth + 1);
          await run(m + 1, b, depth + 1);
          return;
        }
        throw e;
      }
      out.push(...got);
    };
    for (let a = from; a <= to; a += this.logRange) await run(a, Math.min(to, a + this.logRange - 1), 0);
    return out;
  }

  // ---------------------------------------------------------- state

  async getBalance(addr, block) {
    const r = await this.resolve(addr);
    // An account other than the connected one: its Starknet address cannot be
    // recovered from its low 160 bits (A-ALIAS), so its balance is unknown here.
    if (!r) return "0x0";
    const token = await this.valueToken();
    if (!token) return "0x0";
    const b = await this.starkCall(token, SEL.balanceOf, [r.sn], blockId(block));
    return qty(b[0] + ((b[1] ?? 0n) << 128n));
  }

  async getCode(addr) {
    const r = await this.resolve(addr);
    // A hyperdrive contract's code reads as one zero byte (SPEC "Calls": extcodecopy).
    return r && r.contract ? "0x00" : "0x";
  }

  async getNonce(addr, block) {
    if (this.signer && low160(addr) === low160(this.signer.address)) {
      const id = blockId(block);
      return qty(BigInt(await this.rpc.call("starknet_getNonce", [id, F.hex64(this.signer.address)])));
    }
    return "0x0";
  }

  async getBlock(id, full) {
    if (full) throw unsupported("eth_getBlockByNumber with full transactions");
    const b = await this.rpc.call("starknet_getBlockWithTxHashes", [id]);
    const price = BigInt(b.l2_gas_price?.price_in_fri ?? 0);
    return {
      number: b.block_number === undefined ? null : qty(b.block_number), hash: b.block_hash ? hash32(b.block_hash) : null,
      parentHash: hash32(b.parent_hash ?? 0), timestamp: qty(b.timestamp ?? 0), nonce: "0x0000000000000000", difficulty: "0x0",
      gasLimit: "0x0", gasUsed: "0x0", miner: addrOut(low160(b.sequencer_address ?? 0)), extraData: "0x", baseFeePerGas: qty(price),
      transactions: (b.transactions || []).map(hash32),
    };
  }

  async gasPrice() {
    const b = await this.rpc.call("starknet_getBlockWithTxHashes", ["latest"]);
    return qty(BigInt(b.l2_gas_price?.price_in_fri ?? 0));
  }
}

/// Announce a provider to EIP-6963 discovery (dapps that list wallets).
export function announce(provider, info = {}) {
  const detail = Object.freeze({
    info: Object.freeze({
      uuid: info.uuid || "0b6d3b1e-3c7a-4b8e-9f1d-6a2c5e8d4f70",
      name: info.name || "Starknet wallet (hyperdrive)",
      icon: info.icon || "data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxNiAxNiI+PGNpcmNsZSBjeD0iOCIgY3k9IjgiIHI9IjciIGZpbGw9IiM1NTUiLz48L3N2Zz4=",
      rdns: info.rdns || "com.mempoolsurfer.hyperdrive",
    }),
    provider,
  });
  const fire = () => window.dispatchEvent(new CustomEvent("eip6963:announceProvider", { detail }));
  window.addEventListener("eip6963:requestProvider", fire);
  fire();
}

export { bytesToBig, bigToBytes };
