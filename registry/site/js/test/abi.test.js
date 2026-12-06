// The explorer's EVM ABI codec against ethers' (a dev dependency only), and
// the felt-side helpers against hyperdrive's Rust encodings.
import { test } from "node:test";
import assert from "node:assert/strict";
import { AbiCoder, Interface, getAddress } from "ethers";
import * as A from "../src/abi.js";
import * as F from "../src/felt.js";

const coder = AbiCoder.defaultAbiCoder();
const P = (type, components) => ({ type, components });

const cases = [
  [[P("uint256"), P("int256"), P("bool")], [123n, -5n, true]],
  [[P("uint8"), P("int24"), P("address")], [255n, -8388608n, "0x00000000000000000000000000000000000000aa"]],
  [[P("bytes4"), P("bytes32"), P("bytes"), P("string")], ["0xdeadbeef", "0x" + "11".repeat(32), "0x0102030405", "héllo, world"]],
  [[P("uint256[]"), P("string[]"), P("bytes[2]")], [[1n, 2n, 3n], ["a", "", "ccc"], ["0x", "0xff"]]],
  [[P("tuple", [P("uint256"), P("string"), P("address[]")]), P("uint64[3]")], [[7n, "x", ["0x0000000000000000000000000000000000000001"]], [1n, 2n, 3n]]],
  [[P("tuple[]", [P("bytes"), P("int8")])], [[["0x00", -1n], ["0xaabb", 127n]]]],
  [[P("uint256[2][]")], [[[1n, 2n], [3n, 4n]]]],
];

function ethersType(p) {
  if (p.type.startsWith("tuple")) return `(${p.components.map(ethersType).join(",")})${p.type.slice(5)}`;
  return p.type;
}

function norm(v) {
  if (Array.isArray(v)) return v.map(norm);
  if (typeof v === "string" && /^0x[0-9a-fA-F]{40}$/.test(v)) return getAddress(v);
  if (typeof v === "string" && v.startsWith("0x")) return v.toLowerCase();
  return v;
}

test("encode matches ethers", () => {
  for (const [params, values] of cases) {
    const types = params.map(A.parseParam);
    const vals = values.map((v, i) => (params[i].type === "address" ? BigInt(v) : addrToBig(types[i], v)));
    const mine = A.toHex(A.encode(types, vals));
    const theirs = coder.encode(params.map(ethersType), values);
    assert.equal(mine, theirs);
  }
});

function addrToBig(t, v) {
  if (t.kind === "address") return BigInt(v);
  if (t.kind === "array") return v.map((x) => addrToBig(t.elem, x));
  if (t.kind === "tuple") return v.map((x, i) => addrToBig(t.comps[i].type, x));
  return v;
}

test("decode round-trips ethers encodings", () => {
  for (const [params, values] of cases) {
    const data = coder.encode(params.map(ethersType), values);
    const got = A.decode(params.map(A.parseParam), A.fromHex(data));
    assert.deepEqual(norm(got), norm(values));
  }
});

test("selectors, topics, reverts and logs", () => {
  const abi = [
    { type: "function", name: "transfer", inputs: [{ type: "address", name: "to" }, { type: "uint256", name: "amount" }], outputs: [{ type: "bool" }], stateMutability: "nonpayable" },
    { type: "event", name: "Transfer", anonymous: false, inputs: [{ type: "address", name: "from", indexed: true }, { type: "address", name: "to", indexed: true }, { type: "uint256", name: "value", indexed: false }] },
    { type: "error", name: "InsufficientBalance", inputs: [{ type: "address", name: "who" }, { type: "uint256", name: "have" }, { type: "uint256", name: "want" }] },
  ];
  const iface = new Interface(abi);
  assert.equal(A.toHex(A.selector(abi[0])), iface.getFunction("transfer").selector);
  assert.equal(A.toHex(A.eventTopic(abi[1])), iface.getEvent("Transfer").topicHash);
  const err = iface.encodeErrorResult("InsufficientBalance", ["0x00000000000000000000000000000000000000aa", 1, 2]);
  assert.equal(A.decodeRevert(abi, A.fromHex(err)).text, `InsufficientBalance(${getAddress("0x00000000000000000000000000000000000000aa")}, 1, 2)`);
  const e = new Interface(["error Error(string)"]).encodeErrorResult("Error", ["no"]);
  assert.equal(A.decodeRevert(abi, A.fromHex(e)).text, 'Error("no")');
  const p = new Interface(["error Panic(uint256)"]).encodeErrorResult("Panic", [0x11]);
  assert.equal(A.decodeRevert(abi, A.fromHex(p)).text, "Panic(0x11: arithmetic overflow or underflow)");
  const log = iface.encodeEventLog("Transfer", ["0x0000000000000000000000000000000000000001", "0x0000000000000000000000000000000000000002", 5]);
  const d = A.decodeLog(abi, log.topics.map((t) => A.fromHex(t)), A.fromHex(log.data));
  assert.equal(d.item.name, "Transfer");
  assert.equal(d.args[2].value, 5n);
  assert.equal(A.checksum(0xaan), getAddress("0x00000000000000000000000000000000000000aa"));
});

test("hyperdrive byte layout and revert parsing", () => {
  const b = A.fromHex("0x" + "ab".repeat(20));
  const f = F.encodeBytes(b);
  assert.equal(f.length, 3);
  assert.equal(f[0], 20n);
  assert.equal(f[2], 0xabababab000000000000000000000000n);
  assert.deepEqual([...F.decodeBytes(f)], [...b]);
  // A devnet failure message (net.rs revert_data's input shape).
  const msg = "Execution failed. Failure reason:\n(0x68645f726576657274 ('hd_revert'), 0x24 ('$'), 0x4e487b71000000000000000000000000, 0x0, 0x00000011000000000000000000000000).";
  const data = F.revertData(msg);
  assert.equal(A.decodeRevert([], data).text, "Panic(0x11: arithmetic overflow or underflow)");
  const nested = JSON.stringify({ revert_error: { error: '["0x68645f726576657274","0x24","0x4e487b71000000000000000000000000","0x0","0x12000000000000000000000000"]' } });
  assert.equal(A.decodeRevert([], F.revertData(nested)).text, "Panic(0x12: division or modulo by zero)");
  const keys = F.topicKeys(A.fromHex("0x" + "01".repeat(16) + "02".repeat(16)));
  assert.deepEqual(F.topicsOf(keys.map(BigInt)).map(A.toHex), ["0x" + "01".repeat(16) + "02".repeat(16)]);
});

test("typed entry point names (typed.rs)", () => {
  assert.equal(F.snake("balanceOf"), "balance_of");
  assert.equal(F.snake("DOMAIN_SEPARATOR"), "domain_separator");
  assert.equal(F.snake("getERC20Balance"), "get_erc20_balance");
  const fn = (name, ins, mut = "view") => ({ type: "function", name, inputs: ins.map((t) => ({ type: t, name: "" })), outputs: [], stateMutability: mut });
  const m = F.entryPoints([fn("safeTransferFrom", ["address", "address", "uint256"]), fn("safeTransferFrom", ["address", "address", "uint256", "bytes"]), fn("type", []), fn("__x", [])]);
  assert.equal(m["safeTransferFrom(address,address,uint256)"], "safe_transfer_from_address_address_uint256");
  assert.equal(m["safeTransferFrom(address,address,uint256,bytes)"], "safe_transfer_from_address_address_uint256_bytes");
  assert.equal(m["type()"], "type_");
  assert.match(m["__x()"], /^x_0x[0-9a-f]{8}$/);
});

test("Cairo Serde of typed arguments", () => {
  assert.deepEqual(F.serde({ kind: "uint", bits: 256 }, (5n << 128n) + 7n), [7n, 5n]);
  assert.deepEqual(F.serde({ kind: "int", bits: 64 }, -1n), [F.P - 1n]);
  assert.deepEqual(F.serde({ kind: "string" }, "hi"), [0n, 0x6869n, 2n]);
  const long = "a".repeat(31) + "b";
  assert.deepEqual(F.serde({ kind: "string" }, long), [1n, A.bytesToBig(A.utf8("a".repeat(31))), 0x62n, 1n]);
  assert.deepEqual(F.serde({ kind: "array", elem: { kind: "bool" }, len: null }, [true, false]), [2n, 1n, 0n]);
});
