// Solidity ABI: types, signatures, selectors, EVM ABI encoding and decoding.
// The same rules solc and alloy use (the Solidity ABI specification). Values:
// uintN/intN are BigInt, address is a checksummed 0x string, bool, bytesN and
// bytes are 0x hex strings, string is a JS string, arrays and tuples are arrays.

import { keccak_256 } from "@noble/hashes/sha3.js";

const enc = new TextEncoder();
const dec = new TextDecoder("utf-8", { fatal: false });

export function keccak(bytes) {
  return keccak_256(typeof bytes === "string" ? enc.encode(bytes) : bytes);
}

export function toHex(bytes) {
  let s = "0x";
  for (const b of bytes) s += b.toString(16).padStart(2, "0");
  return s;
}

export function fromHex(h) {
  let s = h.startsWith("0x") || h.startsWith("0X") ? h.slice(2) : h;
  if (s.length % 2) throw new Error("odd number of hex digits");
  if (!/^[0-9a-fA-F]*$/.test(s)) throw new Error("not hex");
  const out = new Uint8Array(s.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(s.substr(i * 2, 2), 16);
  return out;
}

export function bytesToBig(b) {
  let v = 0n;
  for (const x of b) v = (v << 8n) | BigInt(x);
  return v;
}

export function bigToBytes(v, n) {
  const out = new Uint8Array(n);
  for (let i = n - 1; i >= 0; i--) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return out;
}

export function utf8(s) {
  return enc.encode(s);
}

export function fromUtf8(b) {
  return dec.decode(b);
}

/// EIP-55 checksummed address of a 160-bit value.
export function checksum(v) {
  const hex = (typeof v === "bigint" ? v : BigInt(v)).toString(16).padStart(40, "0");
  const h = keccak(hex);
  let out = "0x";
  for (let i = 0; i < 40; i++) {
    const nib = (h[i >> 1] >> (i % 2 ? 0 : 4)) & 15;
    out += nib >= 8 ? hex[i].toUpperCase() : hex[i];
  }
  return out;
}

// ---------------------------------------------------------------- types

/// A solc JSON ABI parameter as a type tree.
export function parseParam(p) {
  return parseType(p.type, p.components || []);
}

export function parseType(ty, components) {
  const m = ty.match(/^(.*)\[(\d*)\]$/);
  if (m) {
    return { kind: "array", elem: parseType(m[1], components), len: m[2] === "" ? null : Number(m[2]) };
  }
  if (ty === "tuple") {
    return { kind: "tuple", comps: components.map((c) => ({ name: c.name || "", type: parseParam(c), internal: c.internalType || "" })) };
  }
  if (ty === "address" || ty === "bool" || ty === "string" || ty === "bytes") return { kind: ty };
  let x;
  if ((x = ty.match(/^uint(\d*)$/))) return { kind: "uint", bits: x[1] ? Number(x[1]) : 256 };
  if ((x = ty.match(/^int(\d*)$/))) return { kind: "int", bits: x[1] ? Number(x[1]) : 256 };
  if ((x = ty.match(/^bytes(\d+)$/))) return { kind: "fixed", size: Number(x[1]) };
  if (ty === "function") return { kind: "function" };
  throw new Error(`unsupported type ${ty}`);
}

/// Canonical type string (for signatures): tuples as (a,b).
export function canon(t) {
  switch (t.kind) {
    case "uint": return `uint${t.bits}`;
    case "int": return `int${t.bits}`;
    case "fixed": return `bytes${t.size}`;
    case "array": return `${canon(t.elem)}[${t.len === null ? "" : t.len}]`;
    case "tuple": return `(${t.comps.map((c) => canon(c.type)).join(",")})`;
    case "function": return "function";
    default: return t.kind;
  }
}

/// Display type string: solc's `type` with struct names from internalType.
export function display(p) {
  const it = p.internalType || "";
  if (p.type.startsWith("tuple")) {
    const name = it.replace(/^struct /, "").replace(/\[.*$/, "");
    return name + p.type.slice(5);
  }
  if (it.startsWith("contract ") || it.startsWith("enum ")) return `${p.type}`;
  return p.type;
}

export function signature(item) {
  return `${item.name}(${(item.inputs || []).map((p) => canon(parseParam(p))).join(",")})`;
}

export function selector(item) {
  return keccak(signature(item)).slice(0, 4);
}

export function eventTopic(item) {
  return keccak(signature(item));
}

function isDynamic(t) {
  if (t.kind === "bytes" || t.kind === "string") return true;
  if (t.kind === "array") return t.len === null || isDynamic(t.elem);
  if (t.kind === "tuple") return t.comps.some((c) => isDynamic(c.type));
  return false;
}

function headSize(t) {
  if (isDynamic(t)) return 32;
  if (t.kind === "array") return t.len * headSize(t.elem);
  if (t.kind === "tuple") return t.comps.reduce((a, c) => a + headSize(c.type), 0);
  return 32;
}

// ---------------------------------------------------------------- encode

const U256 = (1n << 256n) - 1n;

function word(v) {
  return bigToBytes(BigInt.asUintN(256, v), 32);
}

function concat(parts) {
  const n = parts.reduce((a, p) => a + p.length, 0);
  const out = new Uint8Array(n);
  let o = 0;
  for (const p of parts) {
    out.set(p, o);
    o += p.length;
  }
  return out;
}

function padRight(b) {
  const n = Math.ceil(b.length / 32) * 32;
  const out = new Uint8Array(n);
  out.set(b);
  return out;
}

function encodeOne(t, v) {
  switch (t.kind) {
    case "uint": {
      const x = BigInt(v);
      if (x < 0n || x >> BigInt(t.bits)) throw new Error(`out of range for uint${t.bits}`);
      return word(x);
    }
    case "int": {
      const x = BigInt(v);
      const lim = 1n << BigInt(t.bits - 1);
      if (x < -lim || x >= lim) throw new Error(`out of range for int${t.bits}`);
      return word(x);
    }
    case "bool": return word(v ? 1n : 0n);
    case "address": {
      const x = BigInt(v);
      if (x < 0n || x >> 160n) throw new Error("address longer than 160 bits");
      return word(x);
    }
    case "fixed": {
      const b = typeof v === "string" ? fromHex(v) : v;
      if (b.length !== t.size) throw new Error(`bytes${t.size} takes exactly ${t.size} bytes`);
      const out = new Uint8Array(32);
      out.set(b);
      return out;
    }
    case "bytes":
    case "string": {
      const b = t.kind === "string" ? utf8(v) : typeof v === "string" ? fromHex(v) : v;
      return concat([word(BigInt(b.length)), padRight(b)]);
    }
    case "array": {
      if (t.len !== null && v.length !== t.len) throw new Error(`expected ${t.len} elements`);
      const body = encodeTuple(v.map(() => t.elem), v);
      return t.len === null ? concat([word(BigInt(v.length)), body]) : body;
    }
    case "tuple": return encodeTuple(t.comps.map((c) => c.type), v);
    default: throw new Error(`cannot encode ${t.kind}`);
  }
}

function encodeTuple(types, values) {
  if (types.length !== values.length) throw new Error("argument count");
  const heads = [];
  const tails = [];
  let off = types.reduce((a, t) => a + headSize(t), 0);
  types.forEach((t, i) => {
    const e = encodeOne(t, values[i]);
    if (isDynamic(t)) {
      heads.push(word(BigInt(off)));
      tails.push(e);
      off += e.length;
    } else heads.push(e);
  });
  return concat([...heads, ...tails]);
}

/// ABI-encode values for a list of types (abi.encode(...)).
export function encode(types, values) {
  return encodeTuple(types, values);
}

/// Calldata of a function item: selector ++ abi.encode(args).
export function encodeCall(item, values) {
  const types = (item.inputs || []).map(parseParam);
  return concat([selector(item), encode(types, values)]);
}

// ---------------------------------------------------------------- decode

function readWord(data, at) {
  if (at + 32 > data.length) throw new Error("data too short");
  return bytesToBig(data.subarray(at, at + 32));
}

function readOffset(data, at) {
  const v = readWord(data, at);
  if (v > BigInt(data.length)) throw new Error("offset out of range");
  return Number(v);
}

function decodeOne(t, data, at) {
  switch (t.kind) {
    case "uint": {
      const v = readWord(data, at);
      if (v >> BigInt(t.bits)) throw new Error(`dirty uint${t.bits}`);
      return v;
    }
    case "int": {
      const v = BigInt.asIntN(256, readWord(data, at));
      if (BigInt.asIntN(t.bits, v) !== v) throw new Error(`dirty int${t.bits}`);
      return v;
    }
    case "bool": {
      const v = readWord(data, at);
      if (v > 1n) throw new Error("dirty bool");
      return v === 1n;
    }
    case "address": {
      const v = readWord(data, at);
      if (v >> 160n) throw new Error("dirty address");
      return checksum(v);
    }
    case "fixed": {
      if (at + 32 > data.length) throw new Error("data too short");
      return toHex(data.subarray(at, at + t.size));
    }
    case "bytes":
    case "string": {
      const len = readWord(data, at);
      if (len > BigInt(data.length)) throw new Error("length out of range");
      const n = Number(len);
      if (at + 32 + n > data.length) throw new Error("data too short");
      const b = data.subarray(at + 32, at + 32 + n);
      return t.kind === "string" ? fromUtf8(b) : toHex(b);
    }
    case "array": {
      let n = t.len;
      let base = at;
      if (n === null) {
        const len = readWord(data, at);
        if (len > BigInt(data.length)) throw new Error("length out of range");
        n = Number(len);
        base = at + 32;
      }
      return decodeTuple(Array(n).fill(t.elem), data, base);
    }
    case "tuple": return decodeTuple(t.comps.map((c) => c.type), data, at);
    default: throw new Error(`cannot decode ${t.kind}`);
  }
}

function decodeTuple(types, data, base) {
  const out = [];
  let at = base;
  for (const t of types) {
    if (isDynamic(t)) out.push(decodeOne(t, data, base + readOffset(data, at)));
    else out.push(decodeOne(t, data, at));
    at += headSize(t);
  }
  return out;
}

/// abi.decode(data, (types...)).
export function decode(types, data) {
  return decodeTuple(types, data, 0);
}

// ---------------------------------------------------------------- reverts and events

export const PANIC = {
  0x01: "assertion failed",
  0x11: "arithmetic overflow or underflow",
  0x12: "division or modulo by zero",
  0x21: "invalid enum value",
  0x22: "invalid storage byte array",
  0x31: "pop on empty array",
  0x32: "array index out of bounds",
  0x41: "out of memory",
  0x51: "call to zero-initialized function",
};

/// Revert data decoded as Error(string), Panic(uint256) or a custom error of the ABI.
/// Returns { kind, name, args: [{name, type, value}], text } or { kind: "raw" }.
export function decodeRevert(abi, data) {
  if (!data || data.length === 0) return { kind: "empty", text: "revert (no data)" };
  if (data.length >= 4) {
    const sel = toHex(data.subarray(0, 4));
    const rest = data.subarray(4);
    try {
      if (sel === "0x08c379a0") {
        const [s] = decode([{ kind: "string" }], rest);
        return { kind: "error", name: "Error", args: [{ name: "", type: { kind: "string" }, value: s }], text: `Error(${JSON.stringify(s)})` };
      }
      if (sel === "0x4e487b71") {
        const [c] = decode([{ kind: "uint", bits: 256 }], rest);
        const why = PANIC[Number(c)] || "unknown panic code";
        return { kind: "panic", name: "Panic", code: c, text: `Panic(0x${c.toString(16)}: ${why})` };
      }
    } catch (e) { /* fall through to raw */ }
    for (const item of abi || []) {
      if (item.type !== "error") continue;
      if (toHex(selector(item)) !== sel) continue;
      try {
        const types = item.inputs.map(parseParam);
        const vals = decode(types, rest);
        const args = item.inputs.map((p, i) => ({ name: p.name, type: types[i], param: p, value: vals[i] }));
        return { kind: "custom", name: item.name, args, text: `${item.name}(${args.map((a) => fmtPlain(a.type, a.value)).join(", ")})` };
      } catch (e) { /* try the next */ }
    }
  }
  return { kind: "raw", text: `revert ${toHex(data)}` };
}

/// One-line text of a value (for summaries; the UI renders richer trees).
export function fmtPlain(t, v) {
  switch (t.kind) {
    case "uint":
    case "int": return v.toString();
    case "bool": return String(v);
    case "string": return JSON.stringify(v);
    case "array": return `[${v.map((x) => fmtPlain(t.elem, x)).join(", ")}]`;
    case "tuple": return `(${v.map((x, i) => fmtPlain(t.comps[i].type, x)).join(", ")})`;
    default: return String(v);
  }
}

/// Decode an EVM log against the ABI's events. topics: Uint8Array[32][], data: Uint8Array.
/// Returns { item, args: [{name, type, param, value, indexed, hashed}] } or null.
export function decodeLog(abi, topics, data) {
  const t0 = topics.length ? toHex(topics[0]) : null;
  for (const item of abi || []) {
    if (item.type !== "event") continue;
    const anon = !!item.anonymous;
    if (!anon && toHex(eventTopic(item)) !== t0) continue;
    const idx = item.inputs.filter((p) => p.indexed);
    const body = item.inputs.filter((p) => !p.indexed);
    if (idx.length !== topics.length - (anon ? 0 : 1)) continue;
    try {
      const bodyVals = decode(body.map(parseParam), data);
      let ti = anon ? 0 : 1;
      let bi = 0;
      const args = item.inputs.map((p) => {
        const type = parseParam(p);
        if (p.indexed) {
          const topic = topics[ti++];
          if (isDynamic(type) || type.kind === "array" || type.kind === "tuple") {
            return { name: p.name, type, param: p, indexed: true, hashed: true, value: toHex(topic) };
          }
          return { name: p.name, type, param: p, indexed: true, value: decodeOne(type, topic, 0) };
        }
        return { name: p.name, type, param: p, indexed: false, value: bodyVals[bi++] };
      });
      return { item, args };
    } catch (e) { /* not this one */ }
  }
  return null;
}

export { U256 };
