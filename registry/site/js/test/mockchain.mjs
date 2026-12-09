// A mock Starknet JSON-RPC for the apps' browser tests: HdRegistry, and
// hyperdrive contracts as JS functions of their EVM calldata (encoded and
// decoded with ethers), events in hyperdrive's EVM layout (HD0130), and
// receipts for the transactions a test signer sends. Nothing here talks to
// a network.

import { Interface, AbiCoder, keccak256, getBytes, toBeHex, zeroPadValue } from "ethers";
import * as F from "../src/felt.js";
import { SEL } from "../src/eip1193.js";

const U128 = (1n << 128n) - 1n;
const bytes = (hex) => getBytes(hex);
const hexOf = (b) => "0x" + Buffer.from(b).toString("hex");

export class MockChain {
  constructor({ registry, head = 1000 }) {
    this.registry = BigInt(registry);
    this.head = head;
    this.byAlias = new Map(); // alias -> sn
    this.bySn = new Map(); // sn -> { alias, handler }
    this.events = [];
    this.sent = [];
    this.calls = [];
  }

  /// A contract at `sn` with EVM alias `alias`; handler(dataHex) -> result hex, or throws { revert: hex }.
  contract(sn, alias, handler) {
    this.byAlias.set(BigInt(alias), BigInt(sn));
    this.bySn.set(BigInt(sn), { alias: BigInt(alias), handler });
  }

  /// A native Starknet token at `sn` linked at `alias` (HdRegistry gives it
  /// an adapter): impl maps Cairo entry points (symbol, balance_of, ...) to
  /// (calldata as bigints) -> result felts.
  native(sn, alias, impl) {
    this.byAlias.set(BigInt(alias), BigInt(sn));
    this.bySn.set(BigInt(sn), { alias: BigInt(alias), native: true, impl });
  }

  /// An EVM log emitted by the contract at `sn`.
  log(sn, topics, data, block) {
    this.events.push({
      from_address: F.hex(BigInt(sn)),
      keys: topics.flatMap((t) => F.topicKeys(bytes(t))),
      data: F.encodeBytes(bytes(data)).map(F.hex),
      block_number: block ?? this.head - 10, block_hash: "0xb10c", transaction_hash: "0x" + (this.events.length + 1).toString(16), transaction_index: 0, event_index: 0,
    });
  }

  /// A signer the page uses (window.__hdDevSigner), recording calls here.
  execute(calls) {
    this.sent.push(calls);
    if (this.onExecute) this.onExecute(calls);
    return "0x" + (0xabc000 + this.sent.length).toString(16);
  }

  revert(hex) {
    const felts = F.encodeBytes(bytes(hex)).map(F.hex).join(", ");
    const e = new Error("Contract error");
    e.rpc = { code: 40, message: "Contract error", data: { revert_error: `0x68645f726576657274, ${felts}` } };
    return e;
  }

  handle(req) {
    try {
      return { jsonrpc: "2.0", id: req.id, result: this.answer(req.method, req.params) };
    } catch (e) {
      if (e.rpc) return { jsonrpc: "2.0", id: req.id, error: e.rpc };
      return { jsonrpc: "2.0", id: req.id, error: { code: -32603, message: String(e.message || e) } };
    }
  }

  answer(method, params) {
    switch (method) {
      case "starknet_blockNumber": return this.head;
      case "starknet_chainId": return "0x534e5f5345504f4c4941";
      case "starknet_getNonce": return "0x" + (this.sent.length + 1).toString(16);
      case "starknet_estimateFee":
        // onEstimate(invoke) may throw this.revert(...) to make the check fail.
        if (this.onEstimate) this.onEstimate(params[0][0]);
        return [{ l2_gas_consumed: "0x100", l1_gas_consumed: "0x0", l1_data_gas_consumed: "0x0", overall_fee: "0x1", unit: "FRI" }];
      case "starknet_call": return this.call(params[0]);
      case "starknet_getEvents": {
        const f = params[0];
        const evs = this.events.filter((e) => (!f.address || BigInt(f.address) === BigInt(e.from_address))
          && e.block_number >= f.from_block.block_number && e.block_number <= (f.to_block.block_number ?? this.head)
          && (f.keys || []).every((opts, i) => !opts.length || opts.some((k) => e.keys[i] !== undefined && BigInt(k) === BigInt(e.keys[i]))));
        return { events: evs };
      }
      case "starknet_getTransactionByHash": {
        const i = this.index(params[0]);
        const calls = this.sent[i];
        const cd = [calls.length];
        for (const c of calls) cd.push(BigInt(c.contract_address), BigInt(F.snSelector(c.entry_point)), c.calldata.length, ...c.calldata.map(BigInt));
        return { type: "INVOKE", sender_address: this.account, calldata: cd.map(F.hex), nonce: "0x" + (i + 1).toString(16), resource_bounds: { l2_gas: { max_amount: "0x1000", max_price_per_unit: "0x1" } } };
      }
      case "starknet_getTransactionReceipt": {
        this.index(params[0]);
        return { block_hash: "0xb10c", block_number: this.head, execution_status: "SUCCEEDED", finality_status: "ACCEPTED_ON_L2", events: [], execution_resources: { l2_gas: 256 }, actual_fee: { amount: "0x100", unit: "FRI" } };
      }
      case "starknet_getBlockWithTxHashes":
        return { block_number: this.head, block_hash: "0xb10c", parent_hash: "0x1", timestamp: 1765000000, transactions: this.sent.map((_, i) => "0x" + (0xabc001 + i).toString(16)), l2_gas_price: { price_in_fri: "0x1" } };
      default:
        throw new Error(`mock: no ${method}`);
    }
  }

  index(hash) {
    const i = Number(BigInt(hash) - 0xabc001n);
    if (!(i >= 0 && i < this.sent.length)) {
      const e = new Error("Transaction hash not found");
      e.rpc = { code: 29, message: "Transaction hash not found" };
      throw e;
    }
    return i;
  }

  call({ contract_address, entry_point_selector: sel, calldata }) {
    const to = BigInt(contract_address);
    const cd = calldata.map(BigInt);
    if (to === this.registry) {
      // onRegistry(selector, calldata) -> felts | undefined: extra entry points.
      const extra = this.onRegistry && this.onRegistry(sel, cd);
      if (extra) return extra.map((v) => F.hex(BigInt(v)));
      if (sel === SEL.resolveWith) {
        const a = cd[0] + (cd[1] << 128n);
        const sn = this.byAlias.get(a);
        return sn ? [F.hex(sn), "0x1", this.bySn.get(sn).native ? "0x1" : "0x0"] : ["0x0", "0x0", "0x0"];
      }
      if (sel === SEL.contractAliasOf) {
        const c = this.bySn.get(cd[0]);
        return c ? [F.hex(c.alias & U128), F.hex(c.alias >> 128n)] : ["0x0", "0x0"];
      }
      if (sel === SEL.valueToken) return ["0x0"];
      throw new Error("mock registry: unknown selector");
    }
    const c = this.bySn.get(to);
    if (c && c.native) {
      const name = Object.keys(c.impl).find((n) => F.snSelector(n) === sel);
      if (!name) throw new Error(`mock native token: no entry point for selector ${sel}`);
      this.calls.push({ to: c.alias, entry: name, calldata: cd });
      return c.impl[name](cd).map((v) => F.hex(BigInt(v)));
    }
    if (!c || sel !== SEL.call) throw new Error(`mock: no contract ${contract_address} / selector ${sel}`);
    const data = hexOf(F.decodeBytes(cd.slice(1)));
    this.calls.push({ to: c.alias, data });
    const out = c.handler(data);
    const enc = F.encodeBytes(bytes(out));
    return [F.hex(enc.length), ...enc.map(F.hex)];
  }
}

/// A contract handler from human-readable ABI and { fnName: (args) => result array }.
export function handler(abi, impl, chain) {
  const iface = new Interface(abi);
  return (data) => {
    const f = iface.parseTransaction({ data });
    if (!f || !impl[f.name]) throw chain.revert("0x");
    const r = impl[f.name](f.args);
    if (r && r.revert) throw chain.revert(r.revert);
    return iface.encodeFunctionResult(f.fragment, r ?? []);
  };
}

export { AbiCoder, keccak256, toBeHex, zeroPadValue };
