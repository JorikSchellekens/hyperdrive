// The EAS app's helpers: schema strings, UIDs as the contracts compute
// them, form values per field type, data encoding and the log index.
// Plus the Vault V2 helpers: cap ids, market data, APY.
import { test } from "node:test";
import assert from "node:assert/strict";
import { AbiCoder, Interface, keccak256, ZeroAddress, ZeroHash, encodeBytes32String, solidityPackedKeccak256, getAddress } from "ethers";
import * as E from "../src/apps/eas-lib.js";
import * as V from "../src/apps/morpho-v2.js";

const coder = AbiCoder.defaultAbiCoder();

test("parseSchema: type name pairs; bad types, missing names and repeated names are refused", () => {
  assert.deepEqual(E.parseSchema("uint256 score, string comment"), [{ type: "uint256", name: "score" }, { type: "string", name: "comment" }]);
  assert.deepEqual(E.parseSchema(" address[] members ,bool ok"), [{ type: "address[]", name: "members" }, { type: "bool", name: "ok" }]);
  assert.deepEqual(E.parseSchema(""), []);
  assert.throws(() => E.parseSchema("uint256"), /not "type name"/);
  assert.throws(() => E.parseSchema("uint257 x"), /not a Solidity type/);
  assert.throws(() => E.parseSchema("uint8 a, bool a"), /used twice/);
  assert.equal(E.schemaString(E.parseSchema("uint256 score, string comment")), "uint256 score,string comment");
});

test("schemaUid is keccak256(abi.encodePacked(schema, resolver, revocable)) (SchemaRegistry._getUID)", () => {
  const s = "bytes32 schemaId,string name";
  assert.equal(E.schemaUid(s, ZeroAddress, true), solidityPackedKeccak256(["string", "address", "bool"], [s, ZeroAddress, true]));
  // EAS's schema-naming schema has this UID on every chain (easscan.org, schema #1 of the naming convention).
  assert.equal(E.NAME_SCHEMA_UID, "0x44d562ac1d7cd77e232978687fea027ace48f719cf1d58c7888e509663bb87fc");
  assert.notEqual(E.schemaUid(s, ZeroAddress, false), E.NAME_SCHEMA_UID);
});

test("attestationUid hashes the attestation fields with abi.encodePacked and the bump (EAS._getUID)", () => {
  const a = { schema: "0x" + "11".repeat(32), recipient: getAddress("0x" + "22".repeat(20)), attester: getAddress("0x" + "33".repeat(20)), time: 1765000000n, expirationTime: 0n, revocable: true, refUID: ZeroHash, data: "0x1234" };
  const packed = "0x" + "11".repeat(32) + "22".repeat(20) + "33".repeat(20) + (1765000000).toString(16).padStart(16, "0") + "0".repeat(16) + "01" + "00".repeat(32) + "1234" + "00000000";
  assert.equal(E.attestationUid(a), keccak256(packed));
  assert.notEqual(E.attestationUid(a, 1), E.attestationUid(a));
});

test("parseValue: each field type from what a person types", () => {
  assert.equal(E.parseValue("uint8", "255"), 255n);
  assert.throws(() => E.parseValue("uint8", "256"), /outside/);
  assert.throws(() => E.parseValue("uint256", "1.5"), /whole number/);
  assert.equal(E.parseValue("int256", "-3"), -3n);
  assert.equal(E.parseValue("bool", true), true);
  assert.equal(E.parseValue("bool", "false"), false);
  assert.equal(E.parseValue("address", "0x" + "ab".repeat(20)), getAddress("0x" + "ab".repeat(20)));
  assert.throws(() => E.parseValue("address", "0x12"), /not an address/);
  assert.equal(E.parseValue("bytes32", "hello"), encodeBytes32String("hello"));
  assert.equal(E.parseValue("bytes32", "0x" + "AA".repeat(32)), "0x" + "aa".repeat(32));
  assert.throws(() => E.parseValue("bytes32", "x".repeat(40)), /longer than 31 bytes/);
  assert.equal(E.parseValue("bytes", "0xdead"), "0xdead");
  assert.equal(E.parseValue("bytes", "hi"), "0x6869");
  assert.deepEqual(E.parseValue("uint256[]", "1, 2,3"), [1n, 2n, 3n]);
  assert.deepEqual(E.parseValue("string[]", '["a,b", "c"]'), ["a,b", "c"]);
  assert.deepEqual(E.parseValue("address[]", ""), []);
});

test("encodeData / decodeData round trip; valueText shows bytes32 strings", () => {
  const f = E.parseSchema("uint256 score,string comment,bytes32 tag,address[] who");
  const vals = [7n, "good", encodeBytes32String("ok"), [getAddress("0x" + "01".repeat(20))]];
  const data = E.encodeData(f, vals);
  assert.equal(data, coder.encode(["uint256", "string", "bytes32", "address[]"], vals));
  const d = E.decodeData(f, data);
  assert.deepEqual(d.map((x) => x.value), vals);
  assert.match(E.valueText("bytes32", d[2].value), /\("ok"\)$/);
  assert.equal(E.valueText("address[]", d[3].value), `[${getAddress("0x" + "01".repeat(20))}]`);
});

test("timestampKey: a 32-byte hex value as is, anything else keccak256 of its text", () => {
  assert.deepEqual(E.timestampKey("0x" + "AB".repeat(32)), { key: "0x" + "ab".repeat(32), hashed: false });
  assert.deepEqual(E.timestampKey("hello"), { key: keccak256(new TextEncoder().encode("hello")), hashed: true });
});

test("indexLogs: Attested then Revoked marks the attestation revoked; Registered and Timestamped are listed", () => {
  const eas = new Interface(E.EAS_ABI), reg = new Interface(E.REGISTRY_ABI);
  const R = getAddress("0x" + "0a".repeat(20)), A = getAddress("0x" + "0b".repeat(20)), S = "0x" + "5c".repeat(32), U = "0x" + "07".repeat(32);
  const log = (iface, name, args, blockNumber, index) => ({ ...iface.encodeEventLog(name, args), blockNumber, index, transactionHash: "0x" + blockNumber.toString(16) });
  const ix = E.indexLogs([log(eas, "Revoked", [R, A, U, S], 12, 0), log(eas, "Attested", [R, A, U, S], 10, 0), log(eas, "Timestamped", ["0x" + "99".repeat(32), 1765000000n], 11, 0)],
    [log(reg, "Registered", [S, A], 9, 0)]);
  assert.equal(ix.attestations.length, 1);
  assert.deepEqual([ix.attestations[0].uid, ix.attestations[0].schema, ix.attestations[0].recipient, ix.attestations[0].attester, ix.attestations[0].revoked], [U, S, R, A, true]);
  assert.deepEqual(ix.schemas.map((s) => [s.uid, s.registerer]), [[S, A]]);
  assert.equal(ix.timestamps[0].time, 1765000000n);
});

test("schemaNames: names attested under the naming schema, revoked ones ignored", () => {
  const S = "0x" + "5c".repeat(32);
  const atts = [{ uid: "0x01", schema: E.NAME_SCHEMA_UID, revoked: false }, { uid: "0x02", schema: E.NAME_SCHEMA_UID, revoked: true }];
  const decoded = new Map([["0x01", { data: coder.encode(["bytes32", "string"], [S, "Rating"]) }], ["0x02", { data: coder.encode(["bytes32", "string"], [S, "Old"]) }]]);
  assert.equal(E.schemaNames(atts, decoded).get(S), "Rating");
});

test("Vault V2 ids: adapter, collateral and market id data as VaultV2 hashes them; market data round trip", () => {
  const ad = getAddress("0x" + "ad".repeat(20)), tok = getAddress("0x" + "c0".repeat(20));
  const mp = { loanToken: getAddress("0x" + "01".repeat(20)), collateralToken: tok, oracle: getAddress("0x" + "02".repeat(20)), irm: getAddress("0x" + "03".repeat(20)), lltv: 77n * 10n ** 16n };
  assert.equal(V.idData.adapter(ad), coder.encode(["string", "address"], ["this", ad]));
  assert.equal(V.idData.collateral(tok), coder.encode(["string", "address"], ["collateralToken", tok]));
  const tuple = "tuple(address,address,address,address,uint256)";
  const arr = [mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv];
  assert.equal(V.idData.market(ad, mp), coder.encode(["string", "address", tuple], ["this/marketParams", ad, arr]));
  assert.equal(V.capId(V.idData.adapter(ad)), keccak256(V.idData.adapter(ad)));
  assert.equal(V.marketIdOf(mp), keccak256(coder.encode(["address", "address", "address", "address", "uint256"], arr)).toLowerCase());
  const back = V.decodeMarketData(V.marketData(mp));
  assert.deepEqual([back.loanToken, back.collateralToken, back.oracle, back.irm, BigInt(back.lltv)], arr);
  assert.equal(V.decodeIdData(V.idData.collateral(tok)).kind, "collateral");
});

test("Vault V2 APY: market supply APYs weighted by the vault's assets, less fees", () => {
  // 100 of 120 assets in a 3% market, nothing in fees: 2.5%.
  const apy = V.v2Apy(120n, [{ assets: 100n, apy: 0.03 }], 0n, 0n);
  assert.ok(Math.abs(apy - 0.025) < 1e-12, String(apy));
  // A 10% performance fee keeps 90% of it.
  assert.ok(Math.abs(V.v2Apy(120n, [{ assets: 100n, apy: 0.03 }], 10n ** 17n, 0n) - 0.0225) < 1e-12);
  assert.equal(V.v2Apy(0n, [], 0n, 0n), null);
  assert.equal(V.selectorOf("addAdapter"), new Interface(["function addAdapter(address)"]).getFunction("addAdapter").selector);
});
