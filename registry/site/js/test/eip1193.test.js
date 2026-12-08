// The EIP-1193 provider: replayed Sepolia responses (recorded by
// `node test/eip1193-live.mjs --record`) through ethers v6, and the
// Starknet <-> EVM mappings against hand-made responses.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { BrowserProvider, Contract, Interface } from "ethers";
import { StarknetEip1193, eventToLog, parseInvoke, SEL, blockId, cairoString } from "../src/eip1193.js";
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

// ---------------------------------------------------------------- native tokens

const STRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
const STRK_EVM = STRK_SN & ((1n << 160n) - 1n);
const MORPHO_SN = 0x06e8176ed6f95fb241dd67418b6a0f0850fb43e48d73a885e1478960afa3253an;
const MORPHO_EVM = 0xbe4b1e3036602ad28c41171383c0a34f28781a3en;
const FULL_ERC20 = new Interface([
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function allowance(address owner, address spender) view returns (uint256)",
  "function transfer(address to, uint256 amount) returns (bool)",
  "function approve(address spender, uint256 amount) returns (bool)",
  "function transferFrom(address from, address to, uint256 amount) returns (bool)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "event Approval(address indexed owner, address indexed spender, uint256 value)",
]);

/// A chain with STRK linked at its low 160 bits through an adapter, and Morpho registered.
function nativeChain(over = {}) {
  const seen = [];
  const base = fakeChain({
    starknet_call: ([{ contract_address: to, entry_point_selector: sel, calldata }]) => {
      const t = BigInt(to);
      if (t === REG && sel === SEL.resolveWith) {
        const alias = BigInt(calldata[0]) + (BigInt(calldata[1]) << 128n);
        if (alias === STRK_EVM) return [F.hex(STRK_SN), "0x1", "0x777"];
        if (alias === MORPHO_EVM) return [F.hex(MORPHO_SN), "0x1", "0x0"];
        return ["0x0", "0x0", "0x0"];
      }
      if (t === REG && sel === SEL.contractAliasOf) {
        const a = BigInt(calldata[0]);
        const v = a === STRK_SN ? STRK_EVM : a === MORPHO_SN ? MORPHO_EVM : 0n;
        return [F.hex(v & ((1n << 128n) - 1n)), F.hex(v >> 128n)];
      }
      if (t === STRK_SN) {
        seen.push([sel, calldata.map(BigInt)]);
        if (sel === F.snSelector("symbol")) return ["0x0", "0x5354524b", "0x4"];
        if (sel === F.snSelector("name")) return ["0x0", "0x537461726b6e657420546f6b656e", "0xe"];
        if (sel === F.snSelector("decimals")) return ["0x12"];
        if (sel === F.snSelector("total_supply")) return ["0x5", "0x1"];
        if (sel === F.snSelector("balance_of")) return [BigInt(calldata[0]) === ACCOUNT ? "0x64" : "0x0", "0x0"];
        if (sel === F.snSelector("allowance")) return ["0x9", "0x0"];
      }
      throw new Error(`unexpected call ${to} ${sel}`);
    },
    ...over,
  });
  base.seen = seen;
  return base;
}

test("native tokens: ERC20 reads go to the token's entry points with Starknet addresses", async () => {
  const rpc = nativeChain();
  const shim = shimOf(rpc);
  shim.setSigner(fakeSigner());
  const provider = new BrowserProvider(shim);
  const strk = new Contract("0x" + STRK_EVM.toString(16).padStart(40, "0"), FULL_ERC20, provider);
  assert.equal(await strk.symbol(), "STRK");
  assert.equal(await strk.name(), "Starknet Token");
  assert.equal(await strk.decimals(), 18n);
  assert.equal(await strk.totalSupply(), 5n + (1n << 128n));
  // The connected account (seen at its low 160 bits) reads at its Starknet address.
  assert.equal(await strk.balanceOf(shim.account()), 100n);
  assert.deepEqual(rpc.seen.at(-1)[1], [ACCOUNT]);
  // A registered contract reads at its Starknet address; an unknown address as its number.
  assert.equal(await strk.allowance(shim.account(), "0x" + MORPHO_EVM.toString(16)), 9n);
  assert.deepEqual(rpc.seen.at(-1)[1], [ACCOUNT, MORPHO_SN]);
  assert.equal(await strk.balanceOf("0x" + "77".repeat(20)), 0n);
  assert.deepEqual(rpc.seen.at(-1)[1], [BigInt("0x" + "77".repeat(20))]);
  assert.equal(await shim.request({ method: "eth_getCode", params: ["0x" + STRK_EVM.toString(16), "latest"] }), "0x00");
  assert.equal(F.snSelector("Transfer"), SEL.transferEvent);
  assert.deepEqual([...cairoString(["0x4d6f7270686f"])].map((c) => String.fromCharCode(c)).join(""), "Morpho");
});

test("native tokens: approve, transfer and transferFrom invoke the token; unknown recipients are refused", async () => {
  const shim = shimOf(nativeChain());
  const s = fakeSigner();
  shim.setSigner(s);
  const to = "0x" + STRK_EVM.toString(16).padStart(40, "0");
  const morpho = "0x" + MORPHO_EVM.toString(16);
  await shim.request({ method: "eth_sendTransaction", params: [{ to, data: FULL_ERC20.encodeFunctionData("approve", [morpho, (1n << 128n) + 3n]) }] });
  assert.deepEqual(s.sent[0], [{ contract_address: F.hex64(STRK_SN), entry_point: "approve", calldata: [F.hex(MORPHO_SN), "0x3", "0x1"] }]);
  await shim.request({ method: "eth_sendTransaction", params: [{ to, data: FULL_ERC20.encodeFunctionData("transfer", [morpho, 5n]) }] });
  assert.deepEqual(s.sent[1], [{ contract_address: F.hex64(STRK_SN), entry_point: "transfer", calldata: [F.hex(MORPHO_SN), "0x5", "0x0"] }]);
  await shim.request({ method: "eth_sendTransaction", params: [{ to, data: FULL_ERC20.encodeFunctionData("transferFrom", [shim.account(), morpho, 1n]) }] });
  assert.deepEqual(s.sent[2], [{ contract_address: F.hex64(STRK_SN), entry_point: "transfer_from", calldata: [F.hex(ACCOUNT), F.hex(MORPHO_SN), "0x1", "0x0"] }]);
  // An account other than the connected one has no known Starknet address: fail closed.
  await assert.rejects(shim.request({ method: "eth_sendTransaction", params: [{ to, data: FULL_ERC20.encodeFunctionData("transfer", ["0x" + "77".repeat(20), 5n]) }] }), /no known Starknet address/);
  await assert.rejects(shim.request({ method: "eth_sendTransaction", params: [{ to, data: FULL_ERC20.encodeFunctionData("approve", [morpho, 1n]), value: "0x1" }] }), /takes no value/);
  assert.equal(s.sent.length, 3);
});

test("wallet_sendCalls: approvals and the action in one invoke, checked first; wallet_getCallsStatus", async () => {
  let estimated = null;
  let receipt = null;
  const rpc = nativeChain({
    starknet_estimateFee: ([[tx]]) => {
      estimated = tx.calldata;
      return [{ l2_gas_consumed: "0x10", overall_fee: "0x1" }];
    },
    starknet_getTransactionByHash: () => ({ type: "INVOKE", sender_address: F.hex(ACCOUNT), calldata: estimated, nonce: "0x5" }),
    starknet_getTransactionReceipt: () => {
      if (!receipt) throw new RpcError({ code: 29, message: "Transaction hash not found" });
      return receipt;
    },
  });
  const shim = shimOf(rpc);
  const s = fakeSigner();
  shim.setSigner(s);
  assert.deepEqual(await shim.request({ method: "wallet_getCapabilities", params: [shim.account()] }), { "0x534e5f5345504f4c4941": { atomic: { status: "supported" } } });
  const strk = "0x" + STRK_EVM.toString(16).padStart(40, "0");
  const morpho = "0x" + MORPHO_EVM.toString(16);
  const approve = FULL_ERC20.encodeFunctionData("approve", [morpho, 7n]);
  const action = FULL_ERC20.encodeFunctionData("transfer", [shim.account(), 7n]);
  const r = await shim.request({ method: "wallet_sendCalls", params: [{ version: "2.0.0", chainId: "0x534e5f5345504f4c4941", from: shim.account(), atomicRequired: true,
    calls: [{ to: strk, data: approve }, { to: morpho, data: action }] }] });
  assert.equal(r.id, "0x" + "feed".padStart(64, "0"));
  // One execute: the native token's own approve entry point, then __evm_call on Morpho.
  assert.equal(s.sent.length, 1);
  assert.deepEqual(s.sent[0], [
    { contract_address: F.hex64(STRK_SN), entry_point: "approve", calldata: [F.hex(MORPHO_SN), "0x7", "0x0"] },
    { contract_address: F.hex64(MORPHO_SN), entry_point: "__evm_call", calldata: words(action) },
  ]);
  // The estimate saw the same two calls.
  assert.equal(BigInt(estimated[0]), 2n);
  assert.equal(BigInt(estimated[1]), STRK_SN);
  assert.equal(estimated[2], F.snSelector("approve"));
  // Status: pending, then confirmed from the receipt.
  assert.equal((await shim.request({ method: "wallet_getCallsStatus", params: [r.id] })).status, 100);
  receipt = { block_hash: "0xb10c", block_number: 990, execution_status: "SUCCEEDED", events: [], execution_resources: { l2_gas: 16 }, actual_fee: { amount: "0x10" } };
  const st = await shim.request({ method: "wallet_getCallsStatus", params: [r.id] });
  assert.equal(st.status, 200);
  assert.equal(st.atomic, true);
  assert.equal(st.receipts[0].transactionHash, r.id);
  receipt = { ...receipt, execution_status: "REVERTED" };
  assert.equal((await shim.request({ method: "wallet_getCallsStatus", params: [r.id] })).status, 500);

  // Refused before the wallet: another chain, no calls, a required capability, a revert in the check.
  await assert.rejects(shim.request({ method: "wallet_sendCalls", params: [{ chainId: "0x1", calls: [{ to: morpho, data: action }] }] }), (e) => e.code === 5710);
  await assert.rejects(shim.request({ method: "wallet_sendCalls", params: [{ calls: [] }] }), (e) => e.code === -32602);
  await assert.rejects(shim.request({ method: "wallet_sendCalls", params: [{ calls: [{ to: morpho, data: action }], capabilities: { paymasterService: {} } }] }), (e) => e.code === 5700);
  const revert = FULL_ERC20.encodeFunctionData("approve", [morpho, 1n]); // any bytes as revert data
  const felts = F.encodeBytes(Uint8Array.from(Buffer.from(revert.slice(2), "hex"))).map(F.hex).join(", ");
  const failing = shimOf(nativeChain({ starknet_estimateFee: () => { throw new RpcError({ code: 41, message: "Transaction execution error", data: { execution_error: `0x68645f726576657274 ('hd_revert'), ${felts}]` } }); } }));
  const s2 = fakeSigner();
  failing.setSigner(s2);
  await assert.rejects(failing.request({ method: "wallet_sendCalls", params: [{ calls: [{ to: strk, data: approve }, { to: morpho, data: action }] }] }), (e) => e.code === 3 && e.data === revert);
  assert.equal(s2.sent.length, 0);
});

test("native tokens: Transfer and Approval events are the token's EVM logs", async () => {
  const strk = "0x" + STRK_EVM.toString(16).padStart(40, "0");
  // Current layout: keys [selector, from, to], data [low, high]; older: everything in data.
  const t1 = { from_address: F.hex(STRK_SN), keys: [SEL.transferEvent, F.hex(ACCOUNT), F.hex(MORPHO_SN)], data: ["0x7", "0x0"] };
  const t2 = { from_address: F.hex(STRK_SN), keys: [SEL.approvalEvent], data: [F.hex(ACCOUNT), F.hex(MORPHO_SN), "0x9", "0x0"] };
  const other = { from_address: F.hex(STRK_SN), keys: [F.snSelector("Other")], data: [] };
  const rpc = nativeChain({
    starknet_getTransactionByHash: () => ({ type: "INVOKE", sender_address: F.hex(ACCOUNT), calldata: ["0x1", F.hex(STRK_SN), F.snSelector("approve"), "0x3", F.hex(MORPHO_SN), "0x9", "0x0"], nonce: "0x1" }),
    starknet_getTransactionReceipt: () => ({ block_hash: "0xb10c", block_number: 990, execution_status: "SUCCEEDED", events: [t1, t2, other], execution_resources: { l2_gas: 1 }, actual_fee: { amount: "0x1" } }),
    starknet_getEvents: ([f]) => {
      assert.deepEqual(f.keys, [[SEL.transferEvent]]);
      return { events: [{ ...t1, block_number: 990, block_hash: "0xb10c", transaction_hash: "0xfeed", transaction_index: 0, event_index: 0 }] };
    },
  });
  const provider = new BrowserProvider(shimOf(rpc));
  const rc = await provider.getTransactionReceipt("0xfeed");
  assert.equal(rc.logs.length, 2);
  const [a, b] = rc.logs.map((l) => FULL_ERC20.parseLog(l));
  assert.equal(a.name, "Transfer");
  assert.equal(BigInt(a.args.from), ACCOUNT_EVM);
  assert.equal(BigInt(a.args.to), MORPHO_EVM);
  assert.equal(a.args.value, 7n);
  assert.equal(b.name, "Approval");
  assert.equal(b.args.value, 9n);
  assert.equal(BigInt(rc.logs[0].address), STRK_EVM);
  const token = new Contract(strk, FULL_ERC20, provider);
  const logs = await token.queryFilter("Transfer", 900, 1000);
  assert.equal(logs.length, 1);
  assert.equal(BigInt(logs[0].args.to), MORPHO_EVM);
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
