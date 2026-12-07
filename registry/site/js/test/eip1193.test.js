// The EIP-1193 provider: replayed Sepolia responses (recorded by
// `node test/eip1193-live.mjs --record`) through ethers v6, and the
// Starknet <-> EVM mappings against hand-made responses.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { BrowserProvider, Contract, Interface } from "ethers";
import { StarknetEip1193, eventToLog, parseInvoke, SEL, blockId } from "../src/eip1193.js";
import { RpcError } from "../src/rpc.js";
import * as F from "../src/felt.js";
import { SEPOLIA, sepoliaChecks } from "./sepolia-cases.mjs";

// ---------------------------------------------------------------- replay

class ReplayRpc {
  constructor(exchanges) {
    this.by = new Map();
    for (const x of exchanges) this.by.set(x.method + JSON.stringify(x.params), x);
  }
  async call(method, params) {
    const x = this.by.get(method + JSON.stringify(params)) || (method === "starknet_blockNumber" ? this.by.get(method + "[]") : null);
    if (!x) throw new Error(`no recorded response for ${method} ${JSON.stringify(params)}`);
    if (x.error) throw new RpcError(x.error);
    return structuredClone(x.result);
  }
  async batch(reqs) {
    return Promise.all(reqs.map(([m, p]) => this.call(m, p).catch((e) => e)));
  }
}

test("Sepolia reads through ethers BrowserProvider (recorded responses)", async () => {
  const fx = JSON.parse(readFileSync(new URL("./fixtures/sepolia.json", import.meta.url)));
  const shim = new StarknetEip1193({ rpc: new ReplayRpc(fx.exchanges), registry: SEPOLIA.registry, chainId: SEPOLIA.chainId });
  const seen = [];
  await sepoliaChecks(new BrowserProvider(shim), (t) => seen.push(t), () => {});
  assert.equal(seen.length, 11);
});

// ---------------------------------------------------------------- a fake chain

const REG = 0x111n;
const TOKEN_SN = 0xabc0000000000000000000000000000000000000000000000000000000000123n;
const TOKEN_EVM = 0x5555555555555555555555555555555555555555n;
const VALUE_TOKEN = 0x49d36570d4e46f48e99674bd3fcc84644ddd6b96f7c741b1562b82f9e004dc7n;
const ACCOUNT = 0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdefn;
const ACCOUNT_EVM = ACCOUNT & ((1n << 160n) - 1n);
const ERC20 = new Interface([
  "function balanceOf(address) view returns (uint256)",
  "function transfer(address to, uint256 amount) returns (bool)",
  "function deposit() payable",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "error Nope(uint256 code)",
]);

const words = (hex) => F.evmCalldata(Uint8Array.from(Buffer.from(hex.slice(2), "hex"))).map(F.hex);
const evmEvent = (from, topics, dataHex) => ({
  from_address: F.hex(from),
  keys: topics.flatMap((t) => F.topicKeys(Uint8Array.from(Buffer.from(t.slice(2), "hex")))),
  data: F.encodeBytes(Uint8Array.from(Buffer.from(dataHex.slice(2), "hex"))).map(F.hex),
});

function fakeChain(over = {}) {
  const calls = [];
  const rpc = {
    calls,
    async call(method, params) {
      calls.push([method, params]);
      if (over[method]) return over[method](params);
      if (method === "starknet_call") {
        const [{ contract_address: to, entry_point_selector: sel, calldata }] = params;
        if (BigInt(to) === REG && sel === SEL.resolveWith) {
          const alias = BigInt(calldata[0]) + (BigInt(calldata[1]) << 128n);
          return alias === TOKEN_EVM ? [F.hex(TOKEN_SN), "0x1", "0x0"] : ["0x0", "0x0", "0x0"];
        }
        if (BigInt(to) === REG && sel === SEL.contractAliasOf) {
          return BigInt(calldata[0]) === TOKEN_SN ? [F.hex(TOKEN_EVM & ((1n << 128n) - 1n)), F.hex(TOKEN_EVM >> 128n)] : ["0x0", "0x0"];
        }
        if (BigInt(to) === REG && sel === SEL.valueToken) return [F.hex(VALUE_TOKEN)];
        if (BigInt(to) === VALUE_TOKEN && sel === SEL.balanceOf) return ["0x2a", "0x0"];
        if (BigInt(to) === TOKEN_SN && sel === SEL.call) {
          const ret = new Uint8Array(32);
          ret[31] = 7;
          return [F.hex(F.encodeBytes(ret).length), ...F.encodeBytes(ret).map(F.hex)];
        }
        throw new Error(`unexpected call ${to} ${sel}`);
      }
      if (method === "starknet_blockNumber") return 1000;
      if (method === "starknet_getNonce") return "0x5";
      if (method === "starknet_getBlockWithTxHashes") return { block_number: 990, block_hash: "0xb10c", parent_hash: "0x1", timestamp: 1700000000, transactions: ["0x99", "0xfeed"], l2_gas_price: { price_in_fri: "0x10" } };
      throw new Error(`unexpected ${method}`);
    },
    async batch(reqs) {
      return Promise.all(reqs.map(([m, p]) => this.call(m, p).catch((e) => e)));
    },
  };
  return rpc;
}

function fakeSigner() {
  const sent = [];
  return { sent, address: F.hex(ACCOUNT), chainId: SEPOLIA.chainId, async execute(calls) { sent.push(calls); return "0xfeed"; } };
}

const shimOf = (rpc) => new StarknetEip1193({ rpc, registry: F.hex(REG), chainId: SEPOLIA.chainId });

test("accounts: the connected account is its low 160 bits; eth_requestAccounts asks for a signer", async () => {
  const shim = shimOf(fakeChain());
  assert.deepEqual(await shim.request({ method: "eth_accounts" }), []);
  await assert.rejects(shim.request({ method: "eth_requestAccounts" }), (e) => e.code === 4001);
  const s = fakeSigner();
  shim.requestSigner = async () => s;
  const changed = [];
  shim.on("accountsChanged", (a) => changed.push(a));
  const acc = await shim.request({ method: "eth_requestAccounts" });
  assert.deepEqual(acc, ["0x" + ACCOUNT_EVM.toString(16).padStart(40, "0")]);
  assert.deepEqual(changed, [acc]);
  assert.equal(await shim.request({ method: "eth_chainId" }), "0x534e5f5345504f4c4941");
});

test("eth_sendTransaction: __evm_call, or approve + __evm_call_value with value", async () => {
  const shim = shimOf(fakeChain());
  const s = fakeSigner();
  shim.setSigner(s);
  const data = ERC20.encodeFunctionData("transfer", ["0x00000000000000000000000000000000000000aa", 5n]);
  const to = "0x" + TOKEN_EVM.toString(16);
  const h = await shim.request({ method: "eth_sendTransaction", params: [{ from: shim.account(), to, data }] });
  assert.equal(h, "0x" + "feed".padStart(64, "0"));
  assert.deepEqual(s.sent[0], [{ contract_address: F.hex64(TOKEN_SN), entry_point: "__evm_call", calldata: words(data) }]);

  const d2 = ERC20.encodeFunctionData("deposit", []);
  await shim.request({ method: "eth_sendTransaction", params: [{ to, data: d2, value: "0x" + (3n << 128n | 9n).toString(16) }] });
  const [approve, call] = s.sent[1];
  assert.equal(approve.entry_point, "approve");
  assert.equal(BigInt(approve.contract_address), VALUE_TOKEN);
  assert.deepEqual(approve.calldata, [F.hex(TOKEN_SN), "0x9", "0x3"]);
  assert.equal(call.entry_point, "__evm_call_value");
  assert.deepEqual(call.calldata, [...words(d2), "0x9", "0x3"]);

  // Unknown targets and other senders are refused.
  await assert.rejects(shim.request({ method: "eth_sendTransaction", params: [{ to: "0x" + "77".repeat(20), data }] }), /no contract is registered/);
  await assert.rejects(shim.request({ method: "eth_sendTransaction", params: [{ from: "0x" + "77".repeat(20), to, data }] }), (e) => e.code === 4100);
});

test("ethers: a send, then eth_getTransactionByHash answers from the sent transaction before the node has it", async () => {
  const rpc = fakeChain({
    starknet_getTransactionByHash: () => { throw new RpcError({ code: 29, message: "Transaction hash not found" }); },
    starknet_getTransactionReceipt: () => { throw new RpcError({ code: 29, message: "Transaction hash not found" }); },
    starknet_estimateFee: ([[tx]]) => {
      assert.equal(tx.sender_address, F.hex64(ACCOUNT));
      assert.equal(tx.nonce, "0x5");
      return [{ l2_gas_consumed: "0x1234", overall_fee: "0x1" }];
    },
  });
  const shim = shimOf(rpc);
  shim.setSigner(fakeSigner());
  const provider = new BrowserProvider(shim);
  const signer = await provider.getSigner();
  assert.equal(signer.address.toLowerCase(), shim.account().toLowerCase());
  const token = new Contract("0x" + TOKEN_EVM.toString(16), ERC20, signer);
  const tx = await token.transfer("0x00000000000000000000000000000000000000aa", 5n);
  assert.equal(tx.hash, "0x" + "feed".padStart(64, "0"));
  assert.equal(tx.gasLimit, 0x1234n);
  assert.equal(tx.nonce, 5);
  assert.equal(tx.from.toLowerCase(), shim.account().toLowerCase());
  assert.equal(await token.balanceOf(signer.address), 7n);
});

test("eth_estimateGas and eth_call: a revert is error 3 with the EVM revert data", async () => {
  const revert = ERC20.encodeErrorResult("Nope", [42n]);
  const felts = F.encodeBytes(Uint8Array.from(Buffer.from(revert.slice(2), "hex"))).map(F.hex).join(", ");
  const fail = () => { throw new RpcError({ code: 41, message: "Transaction execution error", data: { execution_error: `... 0x68645f726576657274 ('hd_revert'), ${felts}]` } }); };
  const shim = shimOf(fakeChain({ starknet_estimateFee: fail }));
  shim.setSigner(fakeSigner());
  const to = "0x" + TOKEN_EVM.toString(16);
  await assert.rejects(shim.request({ method: "eth_estimateGas", params: [{ to, data: "0x" }] }), (e) => e.code === 3 && e.data === revert);
  const token = new Contract(to, ERC20, new BrowserProvider(shim));
  await assert.rejects(token.transfer.estimateGas("0x00000000000000000000000000000000000000aa", 1n), (e) => {
    assert.equal(e.code, "CALL_EXCEPTION");
    assert.equal(e.data, revert);
    assert.equal(ERC20.parseError(e.data).args[0], 42n);
    return true;
  });
  const base = fakeChain();
  const failCall = fakeChain({
    starknet_call: (p) => {
      if (BigInt(p[0].contract_address) !== TOKEN_SN) return base.call("starknet_call", p);
      throw new RpcError({ code: 40, message: "Contract error", data: { revert_error: `0x68645f726576657274, ${felts}` } });
    },
  });
  const token2 = new Contract(to, ERC20, new BrowserProvider(shimOf(failCall)));
  await assert.rejects(token2.balanceOf(to), (e) => e.code === "CALL_EXCEPTION" && e.revert.name === "Nope" && e.revert.args[0] === 42n);
});

test("eth_getBalance (value token), eth_getCode, eth_getTransactionCount, blocks", async () => {
  const shim = shimOf(fakeChain());
  shim.setSigner(fakeSigner());
  assert.equal(await shim.request({ method: "eth_getBalance", params: [shim.account(), "latest"] }), "0x2a");
  assert.equal(await shim.request({ method: "eth_getBalance", params: ["0x" + "77".repeat(20), "latest"] }), "0x0");
  assert.equal(await shim.request({ method: "eth_getCode", params: ["0x" + TOKEN_EVM.toString(16), "latest"] }), "0x00");
  assert.equal(await shim.request({ method: "eth_getCode", params: [shim.account(), "latest"] }), "0x");
  assert.equal(await shim.request({ method: "eth_getTransactionCount", params: [shim.account(), "latest"] }), "0x5");
  const b = await shim.request({ method: "eth_getBlockByNumber", params: ["latest", false] });
  assert.equal(b.number, "0x3de");
  assert.equal(b.transactions.length, 2);
  assert.equal(await shim.request({ method: "eth_gasPrice" }), "0x10");
  assert.deepEqual(blockId("0x10"), { block_number: 16 });
  assert.equal(blockId("pending"), "pre_confirmed");
});

test("unsupported methods answer 4200", async () => {
  const shim = shimOf(fakeChain());
  for (const m of ["personal_sign", "eth_signTypedData_v4", "eth_getStorageAt", "eth_sendRawTransaction", "eth_subscribe", "eth_feeHistory"]) {
    await assert.rejects(shim.request({ method: m, params: [] }), (e) => e.code === 4200, m);
  }
});

test("receipts and logs: hyperdrive events become EVM logs; other events are skipped", async () => {
  const from = "0x00000000000000000000000000000000000000aa";
  const toA = "0x00000000000000000000000000000000000000bb";
  const ev = ERC20.encodeEventLog("Transfer", [from, toA, 1000n]);
  const evm = evmEvent(TOKEN_SN, ev.topics, ev.data);
  const native = { from_address: F.hex(VALUE_TOKEN), keys: ["0x99cd8bde557814842a3121e8ddfd433a539b8c9f14bf31ebf108d12e6196e9"], data: ["0x1", "0x2", "0x3", "0x0"] };
  const invoke = ["0x1", F.hex(TOKEN_SN), SEL.call, ...words(ERC20.encodeFunctionData("transfer", [toA, 1000n]))];
  const rpc = fakeChain({
    starknet_getTransactionByHash: () => ({ type: "INVOKE", sender_address: F.hex(ACCOUNT), calldata: [invoke[0], invoke[1], invoke[2], F.hex(invoke.length - 3), ...invoke.slice(3)], nonce: "0x7", resource_bounds: { l2_gas: { max_amount: "0x100", max_price_per_unit: "0x1" } } }),
    starknet_getTransactionReceipt: () => ({ block_hash: "0xb10c", block_number: 990, execution_status: "SUCCEEDED", events: [native, evm], execution_resources: { l2_gas: 200 }, actual_fee: { amount: "0x3e8", unit: "FRI" } }),
    starknet_getEvents: ([f]) => {
      assert.deepEqual(f.keys, [[F.hex(BigInt(ev.topics[0]) >> 128n)], [F.hex(BigInt(ev.topics[0]) & ((1n << 128n) - 1n))]]);
      return { events: [{ ...evm, block_number: 990, block_hash: "0xb10c", transaction_hash: "0xfeed", transaction_index: 1, event_index: 1 }, { ...native, block_number: 990, block_hash: "0xb10c", transaction_hash: "0xfeed", transaction_index: 1, event_index: 0 }] };
    },
  });
  const shim = shimOf(rpc);
  const provider = new BrowserProvider(shim);
  const rc = await provider.getTransactionReceipt("0xfeed");
  assert.equal(rc.status, 1);
  assert.equal(rc.index, 1);
  assert.equal(rc.gasUsed, 200n);
  assert.equal(rc.gasPrice, 5n);
  assert.equal(rc.logs.length, 1);
  assert.equal(rc.logs[0].index, 1);
  assert.equal(BigInt(rc.logs[0].address), TOKEN_EVM);
  const parsed = ERC20.parseLog(rc.logs[0]);
  assert.equal(parsed.args.value, 1000n);
  assert.equal(BigInt(rc.to), TOKEN_EVM);
  const tx = await provider.getTransaction("0xfeed");
  assert.equal(tx.data, ERC20.encodeFunctionData("transfer", [toA, 1000n]));
  assert.equal(tx.nonce, 7);
  assert.equal(tx.blockNumber, 990);

  const token = new Contract("0x" + TOKEN_EVM.toString(16), ERC20, provider);
  const logs = await token.queryFilter("Transfer", 900, 1000);
  assert.equal(logs.length, 1);
  assert.equal(logs[0].args.to, toA);
});

test("getLogs splits a window the endpoint refuses and follows continuation tokens", async () => {
  const seen = [];
  const rpc = fakeChain({
    starknet_getEvents: ([f]) => {
      const a = f.from_block.block_number, b = f.to_block.block_number;
      seen.push([a, b, f.continuation_token || null]);
      if (b - a > 250) throw new RpcError({ code: 34, message: "block range too large" });
      if (!f.continuation_token && a === 0) return { events: [], continuation_token: "t1" };
      return { events: [] };
    },
  });
  const shim = shimOf(rpc);
  shim.logRange = 1000;
  await shim.request({ method: "eth_getLogs", params: [{ address: "0x" + TOKEN_EVM.toString(16), fromBlock: "0x0", toBlock: "0x3e7" }] });
  assert.ok(seen.some(([a, , t]) => a === 0 && t === "t1"));
  const windows = seen.filter(([a, b]) => b - a <= 250);
  assert.equal(windows.filter(([, , t]) => !t).reduce((n, [a, b]) => n + (b - a + 1), 0), 1000);
});

test("eventToLog and parseInvoke edge cases", () => {
  assert.equal(eventToLog({ keys: ["0x1"], data: ["0x0"] }, 1n), null);
  assert.equal(eventToLog({ keys: [], data: ["0x11", "0x1"] }, 1n), null);
  assert.equal(eventToLog({ keys: [F.hex(1n << 128n), "0x0"], data: ["0x0"] }, 1n), null);
  const l = eventToLog({ keys: [], data: ["0x0"] }, 1n);
  assert.deepEqual(l.topics, []);
  assert.equal(l.data, "0x");
  assert.equal(parseInvoke(["0x1", "0x5", "0x6", "0x2", "0x1"]), null);
  const span = words("0x123456");
  const p = parseInvoke(["0x2", "0x5", "0x6", "0x0", "0x7", SEL.callValue, F.hex(span.length + 2), ...span, "0x9", "0x0"]);
  assert.equal(p.to, 7n);
  assert.equal(p.data, "0x123456");
  assert.equal(p.value, 9n);
});
