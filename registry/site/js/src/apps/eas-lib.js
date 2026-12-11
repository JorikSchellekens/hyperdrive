// EAS without the page: ABIs of EAS and SchemaRegistry v0.26 (the deployed
// sources), schema strings (parse, build, encode and decode attestation
// data, the form value of each field type), schema and attestation UIDs
// exactly as the contracts compute them, and the index of attestations,
// schemas and timestamps built from the Attested, Revoked, Timestamped and
// Registered logs. Unit tests: test/eas.test.js.

import { AbiCoder, ParamType, Interface, getAddress, isHexString, solidityPackedKeccak256, zeroPadValue, hexlify, toUtf8Bytes, encodeBytes32String, decodeBytes32String, ZeroAddress, ZeroHash } from "ethers";

const coder = AbiCoder.defaultAbiCoder();

const ATTESTATION = "(bytes32 uid, bytes32 schema, uint64 time, uint64 expirationTime, uint64 revocationTime, bytes32 refUID, address recipient, address attester, bool revocable, bytes data)";
export const EAS_ABI = [
  "function attest((bytes32 schema, (address recipient, uint64 expirationTime, bool revocable, bytes32 refUID, bytes data, uint256 value) data) request) payable returns (bytes32)",
  "function revoke((bytes32 schema, (bytes32 uid, uint256 value) data) request) payable",
  `function getAttestation(bytes32 uid) view returns (${ATTESTATION})`,
  "function isAttestationValid(bytes32 uid) view returns (bool)",
  "function getTimestamp(bytes32 data) view returns (uint64)",
  "function timestamp(bytes32 data) returns (uint64)",
  "function getSchemaRegistry() view returns (address)",
  "function VERSION() view returns (string)",
  "event Attested(address indexed recipient, address indexed attester, bytes32 uid, bytes32 indexed schema)",
  "event Revoked(address indexed recipient, address indexed attester, bytes32 uid, bytes32 indexed schema)",
  "event Timestamped(bytes32 indexed data, uint64 indexed timestamp)",
  ...["AccessDenied", "AlreadyRevoked", "AlreadyRevokedOffchain", "AlreadyTimestamped", "InsufficientValue", "InvalidAttestation", "InvalidAttestations", "InvalidExpirationTime", "InvalidLength",
    "InvalidOffset", "InvalidRegistry", "InvalidRevocation", "InvalidRevocations", "InvalidSchema", "InvalidVerifier", "Irrevocable", "NotFound", "NotPayable", "WrongSchema", "InvalidSignature"].map((e) => `error ${e}()`),
];
export const REGISTRY_ABI = [
  "function register(string schema, address resolver, bool revocable) returns (bytes32)",
  "function getSchema(bytes32 uid) view returns ((bytes32 uid, address resolver, bool revocable, string schema))",
  "event Registered(bytes32 indexed uid, address registerer)",
  "error AlreadyExists()",
];
export const IFACE = new Interface([...EAS_ABI, ...REGISTRY_ABI.filter((x) => !x.startsWith("event"))]);
export const EAS_IFACE = new Interface(EAS_ABI);
export const REG_IFACE = new Interface(REGISTRY_ABI);

/// What a revert means, for the person who sent it.
export const ERRORS = {
  AccessDenied: "Only the attester can revoke an attestation.",
  AlreadyRevoked: "This attestation is already revoked.",
  AlreadyTimestamped: "This value already has a timestamp: each value can be timestamped once.",
  InvalidExpirationTime: "The expiration time has to be in the future (or none).",
  Irrevocable: "This schema does not allow revocable attestations (or this attestation is not revocable).",
  InvalidSchema: "No schema with this UID is registered.",
  NotFound: "The referenced attestation does not exist.",
  AlreadyExists: "This schema (the same fields, resolver and revocable flag) is already registered. Open it from Schemas.",
  NotPayable: "The schema's resolver does not accept a value.",
  InsufficientValue: "The schema's resolver needs a payment this app does not send.",
};

// ---------------------------------------------------------------- schemas

/// The field types the builder offers (any ABI type parses).
export const FIELD_TYPES = ["address", "string", "bool", "bytes32", "bytes", "uint8", "uint16", "uint32", "uint64", "uint128", "uint256", "int256", "address[]", "string[]", "bytes32[]", "uint256[]"];

/// "uint256 score, string comment" -> [{ type, name }]. Throws on a field
/// that is not "type name" with a valid ABI type, or a repeated name.
export function parseSchema(text) {
  const src = String(text || "").trim();
  if (!src) return [];
  const out = [];
  // Commas inside tuple types do not split fields.
  let depth = 0, cur = "";
  const parts = [];
  for (const c of src) {
    if (c === "(") depth++;
    if (c === ")") depth--;
    if (c === "," && depth === 0) { parts.push(cur); cur = ""; } else cur += c;
  }
  parts.push(cur);
  for (const raw of parts) {
    const p = raw.trim();
    const m = /^(.+?)\s+([A-Za-z_$][A-Za-z0-9_$]*)$/.exec(p);
    if (!m) throw new Error(`"${p}" is not "type name"`);
    let t;
    try {
      t = ParamType.from(m[1].trim());
    } catch (e) {
      throw new Error(`"${m[1].trim()}" is not a Solidity type`);
    }
    if (out.some((f) => f.name === m[2])) throw new Error(`the name "${m[2]}" is used twice`);
    out.push({ type: t.format("sighash"), name: m[2] });
  }
  return out;
}

/// [{ type, name }] -> "uint256 score,string comment" (the form EAS's site uses).
export const schemaString = (fields) => fields.map((f) => `${f.type} ${f.name}`).join(",");

/// The UID SchemaRegistry gives a schema: keccak256(abi.encodePacked(schema, resolver, revocable)).
export const schemaUid = (schema, resolver, revocable) => solidityPackedKeccak256(["string", "address", "bool"], [schema, resolver || ZeroAddress, !!revocable]);

/// The UID EAS gives an attestation (EAS._getUID, bump 0 unless a UID is taken).
export function attestationUid(a, bump = 0) {
  return solidityPackedKeccak256(["bytes32", "address", "address", "uint64", "uint64", "bool", "bytes32", "bytes", "uint32"],
    [a.schema, a.recipient, a.attester, a.time, a.expirationTime, a.revocable, a.refUID, a.data, bump]);
}

/// EAS's schema-naming schema: attest a name for a schema UID under it.
export const NAME_SCHEMA = "bytes32 schemaId,string name";
export const NAME_SCHEMA_UID = schemaUid(NAME_SCHEMA, ZeroAddress, true);

export const encodeData = (fields, values) => coder.encode(fields.map((f) => f.type), values);
export function decodeData(fields, data) {
  const r = coder.decode(fields.map((f) => f.type), data);
  return fields.map((f, i) => ({ ...f, value: plain(r[i]) }));
}
const plain = (v) => (Array.isArray(v) ? [...v].map(plain) : v);

// ---------------------------------------------------------------- form values

const isArray = (t) => /\[\d*\]$/.test(t);
const base = (t) => t.replace(/\[\d*\]$/, "");

/// The value of one field from the text a person typed. Arrays: comma
/// separated, or JSON. bytes32: 0x and 64 hex digits, or text of at most 31
/// bytes (stored as a bytes32 string). Throws with a message for the form.
export function parseValue(type, text) {
  if (isArray(type)) {
    const s = String(text ?? "").trim();
    if (!s) return [];
    let items;
    if (s.startsWith("[")) {
      try { items = JSON.parse(s); } catch (e) { throw new Error("is not a JSON list"); }
      if (!Array.isArray(items)) throw new Error("is not a list");
    } else items = s.split(",").map((x) => x.trim());
    return items.map((x) => parseValue(base(type), typeof x === "string" ? x : JSON.stringify(x)));
  }
  const s = typeof text === "boolean" ? text : String(text ?? "").trim();
  if (type === "bool") return s === true || s === "true" || s === "1" || s === "yes";
  if (type === "string") return String(text ?? "");
  if (type === "address") {
    if (!s) throw new Error("is empty");
    try { return getAddress(s); } catch (e) { throw new Error("is not an address (0x and 40 hex digits)"); }
  }
  const um = /^(u?)int(\d*)$/.exec(type);
  if (um) {
    if (!/^-?\d+$/.test(s)) throw new Error("is not a whole number");
    const v = BigInt(s);
    const bits = BigInt(um[2] || 256);
    if (um[1] === "u" && (v < 0n || v >= 1n << bits)) throw new Error(`is outside 0 to 2^${bits} - 1`);
    if (!um[1] && (v < -(1n << (bits - 1n)) || v >= 1n << (bits - 1n))) throw new Error(`does not fit in int${bits}`);
    return v;
  }
  if (type === "bytes32") {
    if (isHexString(s, 32)) return s.toLowerCase();
    if (!s) return ZeroHash;
    try { return encodeBytes32String(s); } catch (e) { throw new Error("is longer than 31 bytes: enter 0x and 64 hex digits instead"); }
  }
  const bm = /^bytes(\d+)$/.exec(type);
  if (bm) {
    if (!isHexString(s, Number(bm[1]))) throw new Error(`is not 0x and ${2 * Number(bm[1])} hex digits`);
    return s;
  }
  if (type === "bytes") {
    if (!s) return "0x";
    if (isHexString(s)) return s;
    return hexlify(toUtf8Bytes(s));
  }
  throw new Error(`type ${type} is not supported by this form`);
}

/// A decoded value as text: addresses checksummed, bytes32 strings shown as text too.
export function valueText(type, v) {
  if (isArray(type)) return `[${v.map((x) => valueText(base(type), x)).join(", ")}]`;
  if (type === "bool") return v ? "true" : "false";
  if (type === "address") return getAddress(v);
  if (type === "bytes32") {
    try {
      const t = decodeBytes32String(v);
      if (t && /^[\x20-\x7e]+$/.test(t)) return `${v} ("${t}")`;
    } catch (e) { /* not a string */ }
    return v;
  }
  return String(v);
}

/// The 32 bytes timestamp() takes for a piece of data: a 0x hash as is,
/// anything else hashed (keccak256 of its UTF-8 bytes).
export function timestampKey(text) {
  const s = String(text || "").trim();
  if (isHexString(s, 32)) return { key: s.toLowerCase(), hashed: false };
  return { key: solidityPackedKeccak256(["string"], [String(text || "")]), hashed: true };
}

// ---------------------------------------------------------------- the index from logs

/// From EAS and SchemaRegistry logs (ethers Log-like objects with topics,
/// data, blockNumber, index, transactionHash): { attestations: [{ uid,
/// schema, recipient, attester, block, tx, revoked }], schemas: [{ uid,
/// registerer, block, tx }], timestamps: [{ data, time, block, tx }] },
/// oldest first.
export function indexLogs(easLogs, regLogs) {
  const atts = new Map(), schemas = [], timestamps = [];
  const sorted = (l) => [...l].sort((a, b) => a.blockNumber - b.blockNumber || a.index - b.index);
  for (const l of sorted(easLogs)) {
    let ev;
    try { ev = EAS_IFACE.parseLog(l); } catch (e) { continue; }
    if (!ev) continue;
    const at = { block: l.blockNumber, tx: l.transactionHash };
    if (ev.name === "Attested") atts.set(ev.args.uid, { uid: ev.args.uid, schema: ev.args.schema, recipient: getAddress(ev.args.recipient), attester: getAddress(ev.args.attester), revoked: false, ...at });
    else if (ev.name === "Revoked") { const a = atts.get(ev.args.uid); if (a) a.revoked = true; }
    else if (ev.name === "Timestamped") timestamps.push({ data: ev.args.data, time: ev.args.timestamp, ...at });
  }
  for (const l of sorted(regLogs)) {
    let ev;
    try { ev = REG_IFACE.parseLog(l); } catch (e) { continue; }
    if (ev && ev.name === "Registered") schemas.push({ uid: ev.args.uid, registerer: getAddress(ev.args.registerer), block: l.blockNumber, tx: l.transactionHash });
  }
  return { attestations: [...atts.values()], schemas, timestamps };
}

/// Names for schemas from attestations under the naming schema (the latest wins).
export function schemaNames(attestations, decoded) {
  const names = new Map();
  for (const a of attestations) {
    const d = decoded.get(a.uid);
    if (!d || a.revoked || a.schema !== NAME_SCHEMA_UID) continue;
    try {
      const [id, name] = coder.decode(["bytes32", "string"], d.data);
      if (name.trim()) names.set(id, name.trim().slice(0, 60));
    } catch (e) { /* malformed */ }
  }
  return names;
}

export { ZeroAddress, ZeroHash, zeroPadValue };
