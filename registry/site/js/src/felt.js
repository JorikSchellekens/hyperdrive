// Starknet side: felts, selectors, hyperdrive's byte encoding, Cairo Serde of
// the typed entry points (crates/hd-lower/src/typed.rs), revert data.

import { keccak, bytesToBig, bigToBytes, utf8, fromHex, parseParam, toHex } from "./abi.js";

export const P = (1n << 251n) + 17n * (1n << 192n) + 1n;
const MASK250 = (1n << 250n) - 1n;
const U128 = (1n << 128n) - 1n;

export const hex = (v) => "0x" + BigInt(v).toString(16);
export const hex64 = (v) => "0x" + BigInt(v).toString(16).padStart(64, "0");

/// Starknet entry point selector: sn_keccak(name).
export function snSelector(name) {
  return hex(bytesToBig(keccak(name)) & MASK250);
}

/// hyperdrive's byte encoding: [len, 16-byte chunks...], the last chunk
/// left-aligned (hd_cairo::run::encode_bytes).
export function encodeBytes(b) {
  const out = [BigInt(b.length)];
  for (let i = 0; i < b.length; i += 16) {
    const buf = new Uint8Array(16);
    buf.set(b.subarray(i, i + 16));
    out.push(bytesToBig(buf));
  }
  return out;
}

export function decodeBytes(felts) {
  if (!felts.length) throw new Error("empty byte encoding");
  const len = Number(BigInt(felts[0]));
  const n = Math.ceil(len / 16);
  if (felts.length < n + 1) throw new Error("byte encoding shorter than its length");
  const out = new Uint8Array(n * 16);
  for (let i = 0; i < n; i++) {
    const v = BigInt(felts[1 + i]);
    if (v > U128) throw new Error("chunk exceeds 128 bits");
    out.set(bigToBytes(v, 16), i * 16);
  }
  return out.subarray(0, len);
}

/// Calldata of `__evm_call(calldata: Span<felt252>)` and friends: the Span is length-prefixed.
export function evmCalldata(bytes) {
  const e = encodeBytes(bytes);
  return [BigInt(e.length), ...e];
}

/// Result of `__evm_call`/`__evm_staticcall`: a serialized Span `[n, len, chunks...]`.
export function evmResult(felts) {
  return decodeBytes(felts.slice(1));
}

/// Topics of a hyperdrive event: keys are (high, low) u128 pairs (HD0130).
export function topicsOf(keys) {
  const out = [];
  for (let i = 0; i + 1 < keys.length; i += 2) {
    const t = new Uint8Array(32);
    t.set(bigToBytes(BigInt(keys[i]), 16), 0);
    t.set(bigToBytes(BigInt(keys[i + 1]), 16), 16);
    out.push(t);
  }
  return out;
}

export function topicKeys(topic) {
  const v = bytesToBig(topic);
  return [hex(v >> 128n), hex(v & U128)];
}

// ---------------------------------------------------------------- revert data

const REVERT_MARK = "0x68645f726576657274"; // 'hd_revert'
const INVALID_MARK = "0x68645f696e76616c6964"; // 'hd_invalid'

/// The EVM revert data in a Starknet failure message: the felts after
/// 'hd_revert', as [len, chunks...] (crates/hyperdrive/src/net.rs revert_data).
export function revertData(msg) {
  if (typeof msg !== "string") msg = JSON.stringify(msg);
  const at = msg.indexOf(REVERT_MARK);
  if (at < 0) return null;
  let text = "";
  const s = msg.slice(at + REVERT_MARK.length);
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (c === "(" && s[i + 1] === "'") {
      // Short-string annotation `('...')`.
      let prev = " ";
      for (i = i + 1; i < s.length; i++) {
        if (prev === "'" && s[i] === ")") break;
        prev = s[i];
      }
    } else if (c === ")" || c === "]" || c === "}") {
      // End of the panic data. Quotes and backslashes (a JSON-encoded felt
      // list, as starknet-devnet and pathfinder nest it) only separate felts.
      break;
    } else text += c;
  }
  const felts = text.split(/[^0-9a-fA-Fx]+/).filter((t) => t.startsWith("0x")).map((t) => BigInt(t));
  try {
    return decodeBytes(felts);
  } catch (e) {
    return null;
  }
}

export function isInvalid(msg) {
  if (typeof msg !== "string") msg = JSON.stringify(msg);
  return msg.includes(INVALID_MARK);
}

// ---------------------------------------------------------------- typed entry points

/// Cairo snake_case of a Solidity name (typed.rs `snake`).
export function snake(name) {
  let out = "";
  const cs = [...name];
  cs.forEach((c, i) => {
    if (c === "$") {
      out += "_s";
      return;
    }
    if (/[A-Z]/.test(c)) {
      const prev = i > 0 ? cs[i - 1] : null;
      const next = cs[i + 1];
      let boundary = false;
      if (prev !== null && /[a-z0-9]/.test(prev)) boundary = true;
      else if (prev !== null && /[A-Z]/.test(prev)) boundary = next !== undefined && /[a-z]/.test(next);
      if (boundary && !out.endsWith("_")) out += "_";
      out += c.toLowerCase();
    } else out += c;
  });
  return out;
}

const KEYWORDS = new Set(["as", "break", "const", "continue", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "implicits", "let", "loop", "match",
  "mod", "mut", "nopanic", "of", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "type", "use", "while",
  "in", "macro", "crate", "do", "dyn", "move", "try", "typeof", "unsafe", "where", "with", "yield", "Self"]);
const RESERVED = ["constructor", "__evm_call", "__evm_call_value", "__evm_delegatecall", "__evm_staticcall", "__hd_init", "__hd_immutable", "__hd_name",
  "__hd_alias", "__hd_sload", "__hd_run", "__hd_typed", "__hd_ctor_args", "__hd_ctor", "__hd_part", "run_constructor", "start_constructor", "route", "part_class"];

const ident = (s) => (KEYWORDS.has(s) ? s + "_" : s);

function tag(t, comps) {
  switch (t.kind) {
    case "uint": return `uint${t.bits}`;
    case "int": return `int${t.bits}`;
    case "fixed": return `bytes${t.size}`;
    case "array": return t.len === null ? `${tag(t.elem)}_array` : `${tag(t.elem)}_array${t.len}`;
    case "tuple": return snake(t.structName || "");
    default: return t.kind;
  }
}

function structName(internal) {
  // `struct Governor.ProposalCore[]` -> `ProposalCore` (typed.rs struct_name, short form).
  const path = internal.replace(/^struct /, "").replace(/\[.*$/, "");
  const last = path.split(".").pop();
  return last.replace(/[^A-Za-z0-9_]/g, "_");
}

function withStructNames(p) {
  const t = parseParam(p);
  const fix = (t, internal) => {
    if (t.kind === "array") fix(t.elem, internal);
    if (t.kind === "tuple") {
      t.structName = structName(internal);
      t.comps.forEach((c) => fix(c.type, c.internal));
    }
  };
  fix(t, p.internalType || "");
  return t;
}

/// Typed entry point names of a solc ABI: Solidity signature -> Starknet name
/// (typed.rs `generate`). Functions with types the typed ABI cannot carry are left out.
export function entryPoints(abi) {
  const funcs = abi.filter((i) => i.type === "function");
  const count = {};
  for (const f of funcs) count[f.name] = (count[f.name] || 0) + 1;
  const used = new Set(RESERVED);
  const out = {};
  for (const f of funcs) {
    let types;
    try {
      types = f.inputs.map(withStructNames);
      f.outputs.forEach(parseParam);
      if ([...f.inputs, ...f.outputs].some((p) => /function/.test(p.type))) continue;
    } catch (e) {
      continue;
    }
    const sig = `${f.name}(${f.inputs.map((p) => canonOf(parseParam(p))).join(",")})`;
    let name = ident(snake(f.name));
    if (count[f.name] > 1 && types.length) name = `${name}_${types.map((t) => tag(t)).join("_")}`;
    if (name.startsWith("__") || used.has(name)) {
      const sel = toHex(keccak(sig).slice(0, 4)).slice(2);
      name = `${name.replace(/^_+/, "")}_0x${sel}`;
    }
    used.add(name);
    out[sig] = name;
  }
  return out;
}

function canonOf(t) {
  switch (t.kind) {
    case "uint": return `uint${t.bits}`;
    case "int": return `int${t.bits}`;
    case "fixed": return `bytes${t.size}`;
    case "array": return `${canonOf(t.elem)}[${t.len === null ? "" : t.len}]`;
    case "tuple": return `(${t.comps.map((c) => canonOf(c.type)).join(",")})`;
    default: return t.kind;
  }
}

/// Cairo Serde of one Solidity value for a typed entry point argument.
/// Addresses are felts (a Starknet address, or a 160-bit EVM address: the
/// contract maps both to the alias msg.sender would be, rt::alias::alias_of).
export function serde(t, v, out = []) {
  switch (t.kind) {
    case "uint": {
      const x = BigInt(v);
      if (t.bits > 128) out.push(x & U128, x >> 128n);
      else out.push(x);
      break;
    }
    case "int": {
      const x = BigInt(v);
      if (t.bits > 128) {
        const u = BigInt.asUintN(256, x);
        out.push(u & U128, u >> 128n);
      } else out.push(x < 0n ? P + x : x);
      break;
    }
    case "bool": out.push(v ? 1n : 0n); break;
    case "address": out.push(BigInt(v)); break;
    case "fixed": {
      const b = typeof v === "string" ? fromHex(v) : v;
      const x = bytesToBig(b);
      if (t.size === 32) out.push(x & U128, x >> 128n);
      else out.push(x);
      break;
    }
    case "bytes":
    case "string": {
      const b = t.kind === "string" ? utf8(v) : typeof v === "string" ? fromHex(v) : v;
      const full = Math.floor(b.length / 31);
      out.push(BigInt(full));
      for (let i = 0; i < full; i++) out.push(bytesToBig(b.subarray(i * 31, i * 31 + 31)));
      const rest = b.subarray(full * 31);
      out.push(bytesToBig(rest), BigInt(rest.length));
      break;
    }
    case "array":
      out.push(BigInt(v.length));
      for (const x of v) serde(t.elem, x, out);
      break;
    case "tuple":
      t.comps.forEach((c, i) => serde(c.type, v[i], out));
      break;
    default: throw new Error(`no typed form for ${t.kind}`);
  }
  return out;
}

export { toHex };
