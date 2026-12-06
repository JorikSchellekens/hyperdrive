// hyperdrive registry: the interactive part of a contract page.
//
// Reads go through `__evm_staticcall` with EVM ABI calldata: the contract
// runs exactly the bytes an eth_call would send, so results, reverts and
// address values are the Solidity ones, byte for byte, for every function
// (also those the typed ABI skips). Writes go through the typed Starknet
// entry points (crates/hd-lower/src/typed.rs), so wallets show named,
// typed arguments; payable calls with value use `__evm_call_value` after an
// approve of the value token (Starknet calls carry no value). Events are
// the EVM logs as hyperdrive emits them: keys are the topics as (high, low)
// felt pairs, data is [len, 16-byte chunks] (HD0130).

import * as A from "./abi.js";
import * as F from "./felt.js";
import { Rpc, RpcError, errorText } from "./rpc.js";
import { h, copyBtn, short, group, units, parseInt256, relTime } from "./ui.js";

const SEL = {
  static: F.snSelector("__evm_staticcall"),
  call: F.snSelector("__evm_call"),
  alias: F.snSelector("__hd_alias"),
  aliasOf: F.snSelector("alias_of"),
  resolve: F.snSelector("resolve"),
  valueToken: F.snSelector("value_token"),
  approve: F.snSelector("approve"),
};

const norm = (a) => (a ? "0x" + BigInt(a).toString(16) : "");
const same = (a, b) => a && b && BigInt(a) === BigInt(b);

async function main(cfg) {
  const net = cfg.network;
  const rpc = new Rpc(net.rpc);
  const ctx = { cfg, net, rpc, abi: null, entries: cfg.entry_points || null, cache: new Map(), decimals: null, symbol: null, signer: null };
  setupTabs();
  try {
    const r = await fetch(cfg.abi);
    if (!r.ok) throw new Error(`HTTP ${r.status}`);
    ctx.abi = await r.json();
  } catch (e) {
    for (const id of ["live", "read", "write", "events"]) {
      const p = document.getElementById(`x-${id}`);
      if (p) p.replaceChildren(h("p", { class: "muted" }, `The contract ABI could not be loaded (${e.message}).`));
    }
    return;
  }
  if (!ctx.entries) ctx.entries = F.entryPoints(ctx.abi);
  const lazy = { read: () => readTab(ctx), write: () => writeTab(ctx), events: () => eventsTab(ctx) };
  const done = new Set();
  const open = (name) => {
    if (lazy[name] && !done.has(name)) {
      done.add(name);
      lazy[name]();
    }
  };
  document.addEventListener("hd:tab", (e) => open(e.detail));
  open(currentTab());
  overview(ctx);
}

// ---------------------------------------------------------------- tabs

const TABS = ["overview", "read", "write", "events"];

function currentTab() {
  const id = location.hash.slice(1);
  return TABS.includes(id) ? id : "overview";
}

function setupTabs() {
  const bar = document.querySelector(".xtabs");
  if (!bar) return;
  const show = (name, focus) => {
    for (const t of TABS) {
      const btn = bar.querySelector(`[data-tab="${t}"]`);
      const panel = document.getElementById(`tab-${t}`);
      const on = t === name;
      if (btn) {
        btn.setAttribute("aria-selected", String(on));
        btn.tabIndex = on ? 0 : -1;
        if (on && focus) btn.focus();
      }
      if (panel) panel.hidden = !on;
    }
    document.dispatchEvent(new CustomEvent("hd:tab", { detail: name }));
  };
  bar.addEventListener("click", (e) => {
    const b = e.target.closest("[data-tab]");
    if (!b) return;
    e.preventDefault();
    const name = b.dataset.tab;
    history.replaceState(null, "", name === "overview" ? location.pathname + location.search : `#${name}`);
    show(name);
  });
  bar.addEventListener("keydown", (e) => {
    const i = TABS.indexOf(currentTabFromBar(bar));
    let j = null;
    if (e.key === "ArrowRight") j = (i + 1) % TABS.length;
    if (e.key === "ArrowLeft") j = (i + TABS.length - 1) % TABS.length;
    if (j === null) return;
    e.preventDefault();
    const name = TABS[j];
    history.replaceState(null, "", name === "overview" ? location.pathname : `#${name}`);
    show(name, true);
  });
  window.addEventListener("hashchange", () => {
    const id = location.hash.slice(1);
    if (TABS.includes(id)) show(id);
    else if (id && document.getElementById(id) && document.getElementById("tab-overview").contains(document.getElementById(id))) show("overview");
  });
  const id = location.hash.slice(1);
  show(TABS.includes(id) ? id : "overview");
  if (id && !TABS.includes(id)) {
    const t = document.getElementById(id);
    if (t) t.scrollIntoView();
  }
}

function currentTabFromBar(bar) {
  const b = bar.querySelector('[aria-selected="true"]');
  return b ? b.dataset.tab : "overview";
}

// ---------------------------------------------------------------- chain access

async function starkCall(ctx, to, selector, calldata) {
  return (await ctx.rpc.call("starknet_call", [{ contract_address: to, entry_point_selector: selector, calldata: calldata.map(F.hex) }, "latest"])).map(BigInt);
}

function staticReq(ctx, item, args) {
  const data = A.encodeCall(item, args);
  return ["starknet_call", [{ contract_address: ctx.cfg.address, entry_point_selector: SEL.static, calldata: F.evmCalldata(data).map(F.hex) }, "latest"]];
}

/// Outcome of a read: { ok, values, raw } or { ok: false, revert }.
function readOutcome(ctx, item, res) {
  if (res instanceof RpcError || res instanceof Error) {
    const text = errorText(res);
    const data = F.revertData(text);
    if (data) return { ok: false, revert: A.decodeRevert(ctx.abi, data) };
    if (F.isInvalid(text)) return { ok: false, revert: { kind: "invalid", text: "invalid (EVM INVALID opcode or failed assertion)" } };
    return { ok: false, error: res.message || text };
  }
  let raw;
  try {
    raw = F.evmResult(res.map(BigInt));
  } catch (e) {
    return { ok: false, error: `unexpected result: ${e.message}` };
  }
  const types = item.outputs.map(A.parseParam);
  try {
    return { ok: true, values: A.decode(types, raw), raw };
  } catch (e) {
    return { ok: true, values: null, raw };
  }
}

async function evmRead(ctx, item, args) {
  const [m, p] = staticReq(ctx, item, args);
  let res;
  try {
    res = await ctx.rpc.call(m, p);
  } catch (e) {
    res = e;
  }
  return readOutcome(ctx, item, res);
}

/// The Starknet address registered under an EVM alias: { sn, contract } or null. Cached.
async function resolveAlias(ctx, evm) {
  const reg = ctx.net.registry;
  if (!reg) return null;
  const key = "r" + BigInt(evm);
  if (!ctx.cache.has(key)) {
    const v = BigInt(evm);
    ctx.cache.set(key, starkCall(ctx, reg, SEL.resolve, [v & ((1n << 128n) - 1n), v >> 128n]).then(
      (r) => (r[0] === 0n ? null : { sn: r[0], contract: r[1] === 1n }),
      () => null,
    ));
  }
  return ctx.cache.get(key);
}

/// The EVM address a Starknet address has inside a contract (rt::alias::alias_of):
/// its registered alias, else its low 160 bits. { evm, registered }.
async function aliasOf(ctx, sn) {
  const key = "a" + BigInt(sn);
  if (!ctx.cache.has(key)) {
    const reg = ctx.net.registry;
    const low = BigInt(sn) & ((1n << 160n) - 1n);
    ctx.cache.set(key, reg
      ? starkCall(ctx, reg, SEL.aliasOf, [BigInt(sn)]).then((r) => {
        const a = r[0] + (r[1] << 128n);
        return a === 0n ? { evm: low, registered: false } : { evm: a, registered: true };
      }, () => ({ evm: low, registered: false, unknown: true }))
      : Promise.resolve({ evm: low, registered: false, unknown: true }));
  }
  return ctx.cache.get(key);
}

function explorerLink(ctx, kind, v) {
  if (!ctx.net.explorer || v === null || v === undefined) return null;
  return `${ctx.net.explorer}/${kind}/${F.hex64(v)}`;
}

// ---------------------------------------------------------------- values

/// A rendered address: the EVM form, then the Starknet address registered under it.
function addrView(ctx, evm, opts = {}) {
  const cs = A.checksum(BigInt(evm));
  const el = h("span", { class: "xaddr" }, h("span", { class: "mono", title: cs }, opts.short ? short(cs) : cs), copyBtn(cs, "EVM address"));
  if (BigInt(evm) === 0n) {
    el.append(h("span", { class: "faint" }, " address(0)"));
    return el;
  }
  const local = (ctx.cfg.known || {})[cs.toLowerCase()];
  const sn = h("span", { class: "sn" });
  el.append(sn);
  resolveAlias(ctx, evm).then((r) => {
    if (!r) {
      sn.append(h("span", { class: "faint", title: "No Starknet address is registered under this EVM address in the network's HdRegistry. An account's EVM address is the low 160 bits of its Starknet address." }, "not registered"));
      return;
    }
    const s = F.hex64(r.sn);
    const link = local ? `/contracts/${local}/` : explorerLink(ctx, "contract", r.sn);
    sn.append(
      h("span", { class: "faint" }, r.contract ? "contract " : "account "),
      link ? h("a", { class: "mono", href: link, title: s }, short(s)) : h("span", { class: "mono", title: s }, short(s)),
      copyBtn(s, "Starknet address"),
    );
  });
  return el;
}

function valueView(ctx, t, v, hint) {
  switch (t.kind) {
    case "address": return addrView(ctx, v);
    case "uint":
    case "int": {
      const el = h("span", { class: "num mono", title: t.kind === "uint" ? "0x" + v.toString(16) : undefined }, group(v));
      if (hint && hint.decimals !== null && hint.decimals !== undefined && v !== 0n) {
        el.append(h("span", { class: "faint units" }, ` = ${units(v, hint.decimals)}${hint.symbol ? " " + hint.symbol : ""}`));
      }
      return el;
    }
    case "bool": return h("span", { class: `mono bool ${v ? "t" : "f"}` }, String(v));
    case "string": return h("span", { class: "str" }, JSON.stringify(v));
    case "fixed":
    case "bytes": {
      const s = String(v);
      return h("span", { class: "mono hexv" }, s.length > 80 ? h("span", { title: s }, s.slice(0, 66) + "…" + s.slice(-8)) : s, copyBtn(s, "value"));
    }
    case "array": {
      if (!v.length) return h("span", { class: "mono faint" }, "[]");
      return h("ol", { class: "arr", start: "0" }, v.map((x) => h("li", null, valueView(ctx, t.elem, x, hint))));
    }
    case "tuple":
      return h("dl", { class: "tup" }, t.comps.map((c, i) => [h("dt", null, c.name || `[${i}]`), h("dd", null, valueView(ctx, c.type, v[i], hint))]));
    default: return h("span", { class: "mono" }, String(v));
  }
}

function amountHint(ctx, fnName, paramName) {
  if (ctx.decimals === null) return null;
  const n = `${fnName} ${paramName}`.toLowerCase();
  if (/balance|supply|allowance|amount|value|assets|shares/.test(n)) return { decimals: ctx.decimals, symbol: ctx.symbol };
  return null;
}

function outputsView(ctx, item, out) {
  if (!out.ok) return revertView(out);
  if (out.values === null) {
    return h("div", { class: "res" }, h("p", { class: "faint" }, "The return data does not decode with the ABI; raw bytes:"), h("code", { class: "raw" }, A.toHex(out.raw)));
  }
  if (!item.outputs.length) return h("div", { class: "res" }, h("span", { class: "faint" }, "returned no data"));
  return h("div", { class: "res" },
    h("dl", { class: "outs" }, item.outputs.map((p, i) => {
      const t = A.parseParam(p);
      return [h("dt", null, h("span", null, p.name || (item.outputs.length > 1 ? `[${i}]` : "")), h("span", { class: "ty" }, A.display(p))), h("dd", null, valueView(ctx, t, out.values[i], amountHint(ctx, item.name, p.name)))];
    })),
    h("details", { class: "rawd" }, h("summary", null, "Raw return data"), h("code", { class: "raw" }, A.toHex(out.raw))));
}

function revertView(out) {
  if (out.revert) {
    const r = out.revert;
    return h("div", { class: "res bad" }, h("span", { class: "rv" }, "Reverted"), h("code", null, r.text),
      r.kind === "custom" ? h("span", { class: "faint" }, " custom error from this contract's ABI") : null,
      r.kind === "panic" ? h("span", { class: "faint" }, " Solidity panic") : null);
  }
  return h("div", { class: "res bad" }, h("span", { class: "rv" }, "Failed"), h("span", null, " " + (out.error || "unknown error")));
}

// ---------------------------------------------------------------- inputs

/// Form fields for one parameter; returns { el, get() -> rich value (throws) }.
function field(ctx, p, path) {
  const t = A.parseParam(p);
  return fieldOf(ctx, t, p.name || "", A.display(p), path, p);
}

function fieldOf(ctx, t, name, tyText, path, p) {
  const id = `f-${path}`;
  const label = h("label", { for: id }, h("span", { class: "pn" }, name || "value"), h("span", { class: "ty" }, tyText));
  if (t.kind === "tuple") {
    const subs = t.comps.map((c, i) => fieldOf(ctx, c.type, c.name, displayType(c.type, c.internal), `${path}-${i}`));
    const el = h("fieldset", { class: "fs" }, h("legend", null, h("span", { class: "pn" }, name || "tuple"), h("span", { class: "ty" }, tyText)), subs.map((s) => s.el));
    return { el, get: () => subs.map((s) => s.get()) };
  }
  if (t.kind === "array") {
    const list = h("div", { class: "items" });
    const items = [];
    const add = () => {
      const i = items.length;
      const sub = fieldOf(ctx, t.elem, `[${i}]`, displayType(t.elem), `${path}-${i}-${Math.random().toString(36).slice(2, 6)}`);
      const row = h("div", { class: "item" }, sub.el);
      const entry = { sub, row };
      if (t.len === null) {
        row.append(h("button", { type: "button", class: "lnk rm", "aria-label": "Remove item", onclick: () => {
          items.splice(items.indexOf(entry), 1);
          row.remove();
          relabel();
        } }, "Remove"));
      }
      items.push(entry);
      list.append(row);
    };
    const relabel = () => items.forEach((it, i) => {
      const pn = it.row.querySelector(".pn");
      if (pn) pn.textContent = `[${i}]`;
    });
    const n = t.len === null ? 0 : t.len;
    for (let i = 0; i < n; i++) add();
    const el = h("fieldset", { class: "fs" }, h("legend", null, h("span", { class: "pn" }, name || "array"), h("span", { class: "ty" }, tyText)), list,
      t.len === null ? h("button", { type: "button", class: "lnk", onclick: () => { add(); relabel(); } }, "Add item") : null);
    return { el, get: () => items.map((it) => it.sub.get()) };
  }
  if (t.kind === "bool") {
    const sel = h("select", { id }, h("option", { value: "false" }, "false"), h("option", { value: "true" }, "true"));
    return { el: h("div", { class: "fld" }, label, sel), get: () => sel.value === "true" };
  }
  const ph = placeholder(t);
  const input = h("input", { id, type: "text", autocomplete: "off", spellcheck: "false", placeholder: ph, class: t.kind === "string" ? "" : "mono" });
  const note = h("div", { class: "note", "aria-live": "polite" });
  const wrap = h("div", { class: "fld" }, label, input, note);
  const get = () => {
    try {
      const v = parseScalar(t, input.value);
      input.removeAttribute("aria-invalid");
      return v;
    } catch (e) {
      input.setAttribute("aria-invalid", "true");
      note.className = "note err";
      note.textContent = e.message;
      throw new Error(`${name || "value"}: ${e.message}`);
    }
  };
  input.addEventListener("input", () => {
    input.removeAttribute("aria-invalid");
    note.className = "note";
    note.textContent = "";
  });
  // Notes appear while typing (debounced), not on blur: a note added on
  // blur would move the submit button under the pointer.
  let timer;
  const later = (f) => { clearTimeout(timer); timer = setTimeout(f, 250); };
  if (t.kind === "address") {
    input.addEventListener("input", () => later(() => { if (/^0x[0-9a-fA-F]{40,64}$/.test(input.value.trim())) describeAddress(ctx, input.value, note); }));
  }
  if (t.kind === "uint" || t.kind === "int") {
    input.addEventListener("input", () => later(() => {
      if (!input.value.trim()) return;
      try {
        const v = parseScalar(t, input.value);
        if (/e|\./i.test(input.value)) {
          note.className = "note";
          note.textContent = `= ${group(v)}`;
        }
      } catch (e) {
        note.className = "note err";
        note.textContent = e.message;
      }
    }));
  }
  return { el: wrap, get };
}

function displayType(t, internal) {
  if (t.kind === "tuple") {
    const n = (internal || "").replace(/^struct /, "").replace(/\[.*$/, "");
    return n || A.canon(t);
  }
  if (t.kind === "array") return `${displayType(t.elem, internal)}[${t.len === null ? "" : t.len}]`;
  return A.canon(t);
}

function placeholder(t) {
  switch (t.kind) {
    case "address": return "0x… EVM (40 hex digits) or Starknet address";
    case "uint": return `uint${t.bits}: 1000, 0x3e8 or 1.5e18`;
    case "int": return `int${t.bits}: -1000 or 1.5e18`;
    case "fixed": return `0x… exactly ${t.size} bytes`;
    case "bytes": return "0x… hex bytes";
    case "string": return "text";
    default: return "";
  }
}

/// A rich value for one scalar input. Addresses are { evm?, sn? } and resolved later.
function parseScalar(t, text) {
  const s = text.trim();
  switch (t.kind) {
    case "uint": {
      const v = parseInt256(s);
      if (v < 0n) throw new Error("must not be negative");
      if (v >> BigInt(t.bits)) throw new Error(`does not fit uint${t.bits}`);
      return v;
    }
    case "int": {
      const v = parseInt256(s);
      const lim = 1n << BigInt(t.bits - 1);
      if (v < -lim || v >= lim) throw new Error(`does not fit int${t.bits}`);
      return v;
    }
    case "address": {
      if (!/^0x[0-9a-fA-F]{1,64}$/.test(s)) throw new Error("enter a 0x address");
      const v = BigInt(s);
      if (s.length === 42) return { evm: v };
      if (s.length < 42) throw new Error("an EVM address has 40 hex digits; a Starknet address up to 64");
      if (v >= F.P) throw new Error("not a Starknet address (above the field prime)");
      return { sn: v };
    }
    case "fixed": {
      if (!/^0x([0-9a-fA-F]{2})*$/.test(s)) throw new Error("enter 0x and an even number of hex digits");
      if ((s.length - 2) / 2 !== t.size) throw new Error(`bytes${t.size} takes exactly ${t.size} bytes (${t.size * 2} hex digits)`);
      return s.toLowerCase();
    }
    case "bytes": {
      if (!/^0x([0-9a-fA-F]{2})*$/.test(s)) throw new Error("enter 0x and an even number of hex digits");
      return s.toLowerCase();
    }
    case "string": return text;
    default: throw new Error(`type ${t.kind} cannot be entered here`);
  }
}

/// Resolve every address in a rich value: { evm, sn } with both known where possible.
async function resolveRich(ctx, t, v) {
  if (t.kind === "address") {
    if (v.sn !== undefined) {
      const a = await aliasOf(ctx, v.sn);
      return { evm: a.evm, sn: v.sn };
    }
    const r = await resolveAlias(ctx, v.evm);
    return { evm: v.evm, sn: r ? r.sn : null };
  }
  if (t.kind === "array") return Promise.all(v.map((x) => resolveRich(ctx, t.elem, x)));
  if (t.kind === "tuple") return Promise.all(v.map((x, i) => resolveRich(ctx, t.comps[i].type, x)));
  return v;
}

/// The value for EVM ABI encoding (addresses as their EVM form).
function evmValue(t, v) {
  if (t.kind === "address") return v.evm;
  if (t.kind === "array") return v.map((x) => evmValue(t.elem, x));
  if (t.kind === "tuple") return v.map((x, i) => evmValue(t.comps[i].type, x));
  return v;
}

/// The value for a typed entry point (addresses as Starknet addresses when
/// registered; the EVM value otherwise, which the contract maps to the same alias).
function typedValue(t, v) {
  if (t.kind === "address") return v.sn !== null && v.sn !== undefined ? v.sn : v.evm;
  if (t.kind === "array") return v.map((x) => typedValue(t.elem, x));
  if (t.kind === "tuple") return v.map((x, i) => typedValue(t.comps[i].type, x));
  return v;
}

async function describeAddress(ctx, text, note) {
  note.className = "note";
  note.textContent = "";
  let v;
  try {
    v = parseScalar({ kind: "address" }, text);
  } catch (e) {
    note.className = "note err";
    note.textContent = e.message;
    return;
  }
  if (v.sn !== undefined) {
    const a = await aliasOf(ctx, v.sn);
    note.append("EVM address inside the contract: ", h("span", { class: "mono" }, A.checksum(a.evm)),
      h("span", { class: "faint" }, a.registered ? " (registered alias)" : a.unknown ? " (low 160 bits; registry not reachable)" : " (low 160 bits: not registered)"));
  } else {
    const r = await resolveAlias(ctx, v.evm);
    if (r) note.append(r.contract ? "Contract on Starknet: " : "Account on Starknet: ", h("span", { class: "mono" }, short(F.hex64(r.sn))), copyBtn(F.hex64(r.sn), "Starknet address"));
    else note.append(h("span", { class: "faint" }, "No Starknet address is registered under this EVM address."));
  }
}

// ---------------------------------------------------------------- overview

async function overview(ctx) {
  const box = document.getElementById("x-live");
  if (!box) return;
  const { cfg } = ctx;
  const rows = h("dl", { class: "kv live" });
  const state = h("div", { class: "state" });
  box.replaceChildren(h("div", { class: "livehead" }, h("span", { class: "pulse", "aria-hidden": "true" }), h("span", null, `Live from ${ctx.net.name}`), h("span", { class: "faint", id: "x-block" })), rows, state);

  const row = (k, v) => {
    const dd = h("dd", null, v);
    rows.append(h("dt", null, k), dd);
    return dd;
  };
  const verified = row("Class hash", h("span", { class: "faint" }, "checking…"));
  const aliasDd = row("EVM address", h("span", { class: "faint" }, "checking…"));
  const deployDd = cfg.deploy_tx ? row("Deployed in", h("span", { class: "faint" }, "checking…")) : null;
  const main = (cfg.classes || [])[0];
  const reqs = [
    ["starknet_blockNumber", []],
    ["starknet_getClassHashAt", ["latest", cfg.address]],
    ["starknet_call", [{ contract_address: cfg.address, entry_point_selector: SEL.alias, calldata: [] }, "latest"]],
  ];
  if (cfg.deploy_tx) reqs.push(["starknet_getTransactionReceipt", [cfg.deploy_tx]]);
  const [bn, ch, al, rc] = await ctx.rpc.batch(reqs);
  if (!(bn instanceof Error)) document.getElementById("x-block").textContent = `block ${group(BigInt(bn))}`;

  if (ch instanceof Error) {
    verified.replaceChildren(h("span", { class: "vbad" }, "No contract at this address on the network"), h("span", { class: "faint" }, ` (${ch.message})`));
  } else if (main && main.class_hash && same(ch, main.class_hash)) {
    verified.replaceChildren(h("span", { class: "vok" }, "Matches the registry build"), " ", h("span", { class: "mono faint", title: F.hex64(ch) }, short(F.hex64(ch))), copyBtn(F.hex64(ch), "class hash"));
  } else if (main && main.class_hash) {
    verified.replaceChildren(h("span", { class: "vbad" }, "Differs from the registry build"), h("span", { class: "mono faint" }, ` on chain ${short(F.hex64(ch))}, registry ${short(F.hex64(main.class_hash))}`));
  } else {
    verified.replaceChildren(h("span", { class: "mono" }, F.hex64(ch)), h("span", { class: "faint" }, " (the registry records no class hash to compare)"));
  }

  if (al instanceof Error) {
    aliasDd.replaceChildren(h("span", { class: "faint" }, "__hd_alias failed: " + al.message));
  } else {
    const v = BigInt(al[0]) + (BigInt(al[1]) << 128n);
    const cs = A.checksum(v);
    const parts = [h("span", { class: "mono" }, cs), copyBtn(cs, "EVM address"), h("span", { class: "faint" }, " address(this) inside the contract")];
    if (cfg.alias && !same(cfg.alias, v)) parts.push(h("span", { class: "vbad" }, ` registry data says ${cfg.alias}`));
    aliasDd.replaceChildren(...parts);
    resolveAlias(ctx, v).then((r) => {
      if (r && same(r.sn, cfg.address)) aliasDd.append(h("span", { class: "vok sm" }, "resolves back in HdRegistry"));
      else if (ctx.net.registry) aliasDd.append(h("span", { class: "vbad sm" }, "not registered in the network's HdRegistry"));
    });
  }

  if (deployDd) {
    const link = explorerLink(ctx, "tx", cfg.deploy_tx);
    const txEl = link ? h("a", { class: "mono", href: link }, short(F.hex64(cfg.deploy_tx))) : h("span", { class: "mono" }, short(F.hex64(cfg.deploy_tx)));
    if (rc instanceof Error || !rc) deployDd.replaceChildren(txEl, h("span", { class: "faint" }, " (receipt not available)"));
    else deployDd.replaceChildren(txEl, copyBtn(F.hex64(cfg.deploy_tx), "transaction hash"), h("span", { class: "faint" }, ` block ${group(BigInt(rc.block_number ?? 0))}, ${String(rc.execution_status || "").toLowerCase()}`));
  }

  // State at a glance: zero-argument views with simple results.
  const simple = (p) => !/\[|tuple/.test(p.type);
  const views = ctx.abi.filter((i) => i.type === "function" && (i.stateMutability === "view" || i.stateMutability === "pure") && !i.inputs.length && i.outputs.length && i.outputs.every(simple));
  const pref = ["name", "symbol", "decimals", "totalSupply", "owner", "paused", "asset", "totalAssets", "version"];
  views.sort((a, b) => ((pref.indexOf(a.name) + 1 || 99) - (pref.indexOf(b.name) + 1 || 99)) || a.name.localeCompare(b.name));
  const pick = views.slice(0, 12);
  if (!pick.length) return;
  const res = await ctx.rpc.batch(pick.map((f) => staticReq(ctx, f, [])));
  const outs = pick.map((f, i) => readOutcome(ctx, f, res[i]));
  pick.forEach((f, i) => {
    if (f.name === "decimals" && outs[i].ok && outs[i].values) ctx.decimals = Number(outs[i].values[0]);
    if (f.name === "symbol" && outs[i].ok && outs[i].values && typeof outs[i].values[0] === "string") ctx.symbol = outs[i].values[0];
  });
  const tiles = pick.map((f, i) => {
    const o = outs[i];
    let v;
    if (!o.ok) v = h("span", { class: "faint" }, o.revert ? o.revert.text : "failed");
    else if (!o.values) v = h("code", null, A.toHex(o.raw));
    else v = f.outputs.length === 1 ? valueView(ctx, A.parseParam(f.outputs[0]), o.values[0], amountHint(ctx, f.name, f.outputs[0].name)) : h("dl", { class: "tup" }, f.outputs.map((p, j) => [h("dt", null, p.name || `[${j}]`), h("dd", null, valueView(ctx, A.parseParam(p), o.values[j]))]));
    return h("div", { class: "tile" }, h("span", { class: "k" }, f.name), h("div", { class: "v" }, v));
  });
  state.replaceChildren(h("h3", null, "State"), h("div", { class: "tiles" }, tiles));
  if (views.length > pick.length) state.append(h("p", { class: "faint sm" }, `${views.length - pick.length} more in `, h("a", { href: "#read" }, "Read")));
}

// ---------------------------------------------------------------- read

function fnList(ctx, items, kind) {
  const filter = h("input", { type: "search", placeholder: "Filter functions", "aria-label": "Filter functions", class: "ff" });
  const list = h("div", { class: "fns" });
  const count = h("span", { class: "faint" });
  const expand = h("button", { type: "button", class: "lnk" }, "Expand all");
  const head = h("div", { class: "fhead" }, h("label", { class: "search" }, filter), count, expand);
  const cards = items.map((item, i) => fnCard(ctx, item, i + 1, kind));
  list.append(...cards.map((c) => c.el));
  const apply = () => {
    const q = filter.value.trim().toLowerCase();
    let n = 0;
    cards.forEach((c) => {
      const show = !q || c.search.includes(q);
      c.el.hidden = !show;
      if (show) n++;
    });
    count.textContent = `${n} of ${cards.length} functions`;
  };
  filter.addEventListener("input", apply);
  expand.addEventListener("click", () => {
    const openAll = expand.textContent === "Expand all";
    cards.forEach((c) => { if (!c.el.hidden) c.el.open = openAll; });
    expand.textContent = openAll ? "Collapse all" : "Expand all";
  });
  apply();
  return { el: h("div", null, head, list), cards };
}

function fnCard(ctx, item, n, kind) {
  const sig = A.signature(item);
  const ins = item.inputs.map((p) => `${A.display(p)}${p.name ? " " + p.name : ""}`).join(", ");
  const outs = item.outputs.length ? ` returns (${item.outputs.map((p) => `${A.display(p)}${p.name ? " " + p.name : ""}`).join(", ")})` : "";
  const mut = item.stateMutability;
  const inline = h("span", { class: "inl" });
  const summary = h("summary", null, h("span", { class: "n" }, String(n)), h("span", { class: "fname" }, item.name),
    h("span", { class: "fsig mono" }, `(${ins})${outs}`),
    mut === "payable" ? h("span", { class: "badge divergent plain" }, "payable") : null,
    mut === "pure" ? h("span", { class: "badge plain" }, "pure") : null, inline);
  const el = h("details", { class: "fn", id: `fn-${kind}-${A.toHex(A.selector(item)).slice(2)}` }, summary);
  const body = h("div", { class: "fbody" });
  el.append(body);
  const card = { el, item, sig, inline, search: `${item.name} ${sig} ${ins}`.toLowerCase(), built: false };
  el.addEventListener("toggle", () => {
    if (el.open && !card.built) {
      card.built = true;
      (kind === "read" ? buildRead : buildWrite)(ctx, card, body);
    }
  });
  return card;
}

function selInfo(ctx, item) {
  const sig = A.signature(item);
  const typed = ctx.entries[sig];
  return h("p", { class: "meta faint" }, "Selector ", h("code", null, A.toHex(A.selector(item))),
    typed ? [" · Starknet entry point ", h("code", null, typed)] : " · no typed entry point (reachable through __evm_call)");
}

function buildRead(ctx, card, body) {
  const { item } = card;
  const fields = item.inputs.map((p, i) => field(ctx, p, `r-${A.toHex(A.selector(item)).slice(2)}-${i}`));
  const out = h("div", { class: "out", "aria-live": "polite" });
  const btn = h("button", { type: "submit", class: "btn primary sm" }, "Query");
  const form = h("form", { class: "fform", novalidate: true }, fields.map((f) => f.el), h("div", { class: "factions" }, btn, h("span", { class: "faint sm" }, "eth_call semantics through __evm_staticcall")));
  form.addEventListener("submit", async (e) => {
    e.preventDefault();
    let args;
    try {
      args = fields.map((f) => f.get());
    } catch (err) {
      out.replaceChildren(h("p", { class: "note err" }, err.message));
      return;
    }
    btn.disabled = true;
    btn.textContent = "Querying…";
    try {
      const types = item.inputs.map(A.parseParam);
      const rich = await Promise.all(args.map((a, i) => resolveRich(ctx, types[i], a)));
      const vals = rich.map((a, i) => evmValue(types[i], a));
      const t0 = performance.now();
      const o = await evmRead(ctx, item, vals);
      const ms = Math.round(performance.now() - t0);
      out.replaceChildren(outputsView(ctx, item, o), h("p", { class: "faint sm" }, `${ms} ms · block latest`), sncastHint(ctx, item, rich));
      if (!item.inputs.length) card.inline.replaceChildren(inlineValue(ctx, item, o));
    } catch (err) {
      out.replaceChildren(h("p", { class: "note err" }, err.message));
    } finally {
      btn.disabled = false;
      btn.textContent = "Query";
    }
  });
  body.append(selInfo(ctx, item), form, out);
  if (!item.inputs.length) form.requestSubmit();
}

function sncastHint(ctx, item, rich) {
  const name = ctx.entries[A.signature(item)];
  if (!name) return null;
  let cd;
  try {
    const types = item.inputs.map(A.parseParam);
    cd = rich.flatMap((v, i) => F.serde(types[i], typedValue(types[i], v)));
  } catch (e) {
    return null;
  }
  const cmd = `sncast call --contract-address ${ctx.cfg.address} --function ${name}${cd.length ? " --calldata " + cd.map(F.hex).join(" ") : ""}`;
  return h("details", { class: "rawd" }, h("summary", null, "Same call from the command line"), h("div", { class: "cmd" }, h("pre", null, h("code", null, cmd)), copyBtn(cmd, "command")));
}

function inlineValue(ctx, item, o) {
  if (!o.ok) return h("span", { class: "vbad sm" }, "reverts");
  if (!o.values) return h("span", { class: "mono faint" }, short(A.toHex(o.raw)));
  if (item.outputs.length !== 1) return h("span", { class: "faint sm" }, `${item.outputs.length} values`);
  const t = A.parseParam(item.outputs[0]);
  const v = o.values[0];
  if (t.kind === "uint" || t.kind === "int") return h("span", { class: "mono" }, group(v));
  if (t.kind === "address") return h("span", { class: "mono" }, short(A.checksum(BigInt(v))));
  if (t.kind === "string") return h("span", null, JSON.stringify(v.length > 40 ? v.slice(0, 40) + "…" : v));
  if (t.kind === "bool") return h("span", { class: "mono" }, String(v));
  if (t.kind === "fixed" || t.kind === "bytes") return h("span", { class: "mono" }, short(v));
  return h("span", { class: "faint sm" }, A.display(item.outputs[0]));
}

function readTab(ctx) {
  const box = document.getElementById("x-read");
  const items = ctx.abi.filter((i) => i.type === "function" && (i.stateMutability === "view" || i.stateMutability === "pure"));
  if (!items.length) {
    box.replaceChildren(h("p", { class: "muted" }, "This contract has no view or pure functions."));
    return;
  }
  const { el, cards } = fnList(ctx, items, "read");
  box.replaceChildren(el);
  // Zero-argument views: values inline, in one batch.
  const zero = cards.filter((c) => !c.item.inputs.length);
  if (!zero.length) return;
  zero.forEach((c) => c.inline.replaceChildren(h("span", { class: "faint sm" }, "…")));
  ctx.rpc.batch(zero.map((c) => staticReq(ctx, c.item, []))).then((res) => {
    zero.forEach((c, i) => c.inline.replaceChildren(inlineValue(ctx, c.item, readOutcome(ctx, c.item, res[i]))));
  });
}

// ---------------------------------------------------------------- write

function signerBar(ctx, onChange) {
  const bar = h("div", { class: "signer" });
  const render = () => {
    const s = ctx.signer;
    if (s) {
      const wrong = s.chainId && ctx.net.chain_id && BigInt(s.chainId) !== BigInt(ctx.net.chain_id);
      bar.replaceChildren(
        h("span", { class: "dot ok", "aria-hidden": "true" }),
        h("span", null, s.name, " "), h("span", { class: "mono", title: F.hex64(s.address) }, short(F.hex64(s.address))), copyBtn(F.hex64(s.address), "account address"),
        wrong ? h("span", { class: "vbad sm" }, `wallet is on another network; switch it to ${ctx.net.name}`) : null,
        h("button", { type: "button", class: "lnk", onclick: () => { ctx.signer = null; render(); onChange(); } }, "Disconnect"),
      );
      aliasOf(ctx, s.address).then((a) => {
        if (ctx.signer === s) bar.insertBefore(h("span", { class: "faint sm" }, ` msg.sender ${short(A.checksum(a.evm))} `), bar.querySelector(".lnk"));
      });
      return;
    }
    const menu = h("div", { class: "wallets" });
    const btn = h("button", { type: "button", class: "btn primary sm" }, "Connect wallet");
    btn.addEventListener("click", async () => {
      menu.replaceChildren();
      const { wallets } = await import("./wallet.js");
      const ws = wallets();
      for (const w of ws) {
        menu.append(h("button", { type: "button", class: "wbtn", onclick: async () => {
          try {
            const { connect } = await import("./wallet.js");
            ctx.signer = await connect(w, ctx.net.chain_id);
            ctx.signer.onchange = () => { render(); onChange(); };
            render();
            onChange();
          } catch (e) {
            menu.append(h("p", { class: "note err" }, `Not connected: ${e.message || e}`));
          }
        } }, w.icon ? h("img", { src: w.icon, alt: "", width: "20", height: "20" }) : null, w.name));
      }
      if (!ws.length) menu.append(h("p", { class: "faint sm" }, "No Starknet wallet found in this browser. Install Ready (formerly Argent X) or Braavos, then reload."));
      if (ctx.net.dev && window.__hdDevSigner) {
        menu.append(h("button", { type: "button", class: "wbtn dev", onclick: async () => {
          try {
            ctx.signer = await window.__hdDevSigner.signer(ctx.net.rpc[0], 0);
            render();
            onChange();
          } catch (e) {
            menu.append(h("p", { class: "note err" }, `Devnet account: ${e.message}`));
          }
        } }, "Devnet account #0 (local testing only)"));
      }
    });
    bar.replaceChildren(btn, h("span", { class: "faint sm" }, `Sign with a Starknet wallet on ${ctx.net.name}. Nothing is sent without your confirmation in the wallet.`), menu);
  };
  render();
  return bar;
}

function writeTab(ctx) {
  const box = document.getElementById("x-write");
  const items = ctx.abi.filter((i) => i.type === "function" && !(i.stateMutability === "view" || i.stateMutability === "pure"));
  if (!items.length) {
    box.replaceChildren(h("p", { class: "muted" }, "This contract has no functions that change state."));
    return;
  }
  const { el } = fnList(ctx, items, "write");
  const bar = signerBar(ctx, () => document.dispatchEvent(new Event("hd:signer")));
  box.replaceChildren(bar, h("p", { class: "muted sm intro" },
    "Calls go to the typed Starknet entry points, so the wallet shows each argument by name and type. ",
    "Before the wallet opens, the call is checked against the current state; a revert is shown decoded and nothing is sent unless you choose to. ",
    "Payable value travels as the network's value token: the call approves the token, then runs through ", h("code", null, "__evm_call_value"), "."), el);
}

function buildWrite(ctx, card, body) {
  const { item } = card;
  const fields = item.inputs.map((p, i) => field(ctx, p, `w-${A.toHex(A.selector(item)).slice(2)}-${i}`));
  let valueIn = null;
  let valueField = null;
  if (item.stateMutability === "payable") {
    valueIn = h("input", { type: "text", class: "mono", placeholder: "0.0", autocomplete: "off", id: `v-${A.toHex(A.selector(item)).slice(2)}` });
    const tok = h("span", { class: "ty" }, "value token");
    valueField = h("div", { class: "fld" }, h("label", { for: valueIn.id }, h("span", { class: "pn" }, "msg.value"), tok), valueIn,
      h("div", { class: "note" }, "In whole tokens (18 decimals). Leave empty for 0."));
    valueToken(ctx).then((t) => { if (t) tok.textContent = `${t.symbol || "token"} ${short(F.hex64(t.address))}`; });
  }
  const out = h("div", { class: "out", "aria-live": "polite" });
  const btn = h("button", { type: "submit", class: "btn primary sm" }, "Send");
  const path = h("span", { class: "faint sm" });
  const setPath = () => {
    const typed = ctx.entries[A.signature(item)];
    path.textContent = typed ? `Starknet entry point ${typed}` : "raw entry point __evm_call";
  };
  setPath();
  const form = h("form", { class: "fform", novalidate: true }, fields.map((f) => f.el), valueField, h("div", { class: "factions" }, btn, path));
  const sync = () => { btn.textContent = ctx.signer ? "Send" : "Connect a wallet to send"; };
  sync();
  document.addEventListener("hd:signer", sync);
  form.addEventListener("submit", async (e) => {
    e.preventDefault();
    if (!ctx.signer) {
      const b = document.querySelector(".signer .btn");
      if (b) { b.focus(); b.click(); }
      return;
    }
    let args;
    let value = 0n;
    try {
      args = fields.map((f) => f.get());
      if (valueIn && valueIn.value.trim()) value = parseAmount(valueIn.value, 18);
    } catch (err) {
      out.replaceChildren(h("p", { class: "note err" }, err.message));
      return;
    }
    btn.disabled = true;
    try {
      const types = item.inputs.map(A.parseParam);
      const rich = await Promise.all(args.map((a, i) => resolveRich(ctx, types[i], a)));
      const calls = await buildCalls(ctx, item, types, rich, value);
      out.replaceChildren(callsView(ctx, calls, value));
      const pre = await preflight(ctx, calls);
      if (pre && !pre.ok) {
        const go = h("button", { type: "button", class: "btn sm" }, "Send anyway");
        out.append(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Would revert"), h("code", null, pre.text), h("div", { class: "factions" }, go)));
        go.addEventListener("click", () => { go.disabled = true; send(ctx, calls, out); });
        return;
      }
      if (pre && pre.ok) out.append(h("p", { class: "faint sm" }, `Checked against the current state: succeeds${pre.fee ? `, estimated fee ${pre.fee}` : ""}. Confirm in the wallet.`));
      await send(ctx, calls, out);
    } catch (err) {
      out.append(h("p", { class: "note err" }, err.message || String(err)));
    } finally {
      btn.disabled = false;
    }
  });
  body.append(selInfo(ctx, item), form, out);
}

function parseAmount(text, decimals) {
  const s = text.trim();
  const m = s.match(/^(\d*)(?:\.(\d*))?$/);
  if (!m || (!m[1] && !m[2])) throw new Error("msg.value: enter an amount like 0.01");
  const frac = (m[2] || "");
  if (frac.length > decimals) throw new Error(`msg.value: at most ${decimals} decimals`);
  return BigInt(m[1] || "0") * 10n ** BigInt(decimals) + BigInt(frac.padEnd(decimals, "0") || "0");
}

async function valueToken(ctx) {
  if (!ctx.cache.has("vt")) {
    ctx.cache.set("vt", (async () => {
      let addr = ctx.net.value_token ? BigInt(ctx.net.value_token) : null;
      if (ctx.net.registry) {
        try {
          const r = await starkCall(ctx, ctx.net.registry, SEL.valueToken, []);
          if (r[0] !== 0n) addr = r[0];
        } catch (e) { /* keep the data's */ }
      }
      if (!addr) return null;
      let symbol = null;
      try {
        const r = await starkCall(ctx, F.hex(addr), F.snSelector("symbol"), []);
        symbol = shortString(r[r.length - 2 > 0 ? 1 : 0]) || null;
      } catch (e) { /* unnamed */ }
      return { address: addr, symbol };
    })());
  }
  return ctx.cache.get("vt");
}

function shortString(v) {
  if (v === undefined) return "";
  let s = "";
  let x = BigInt(v);
  while (x > 0n) {
    s = String.fromCharCode(Number(x & 0xffn)) + s;
    x >>= 8n;
  }
  return /^[\x20-\x7e]+$/.test(s) ? s : "";
}

async function buildCalls(ctx, item, types, rich, value) {
  const to = ctx.cfg.address;
  if (value > 0n) {
    const t = await valueToken(ctx);
    if (!t) throw new Error("the network's registry has no value token, so this call cannot carry value");
    const data = A.encodeCall(item, rich.map((v, i) => evmValue(types[i], v)));
    const lo = value & ((1n << 128n) - 1n);
    const hi = value >> 128n;
    return [
      { contract_address: F.hex64(t.address), entry_point: "approve", calldata: [BigInt(to), lo, hi].map(F.hex), label: `approve(${short(to)}, ${group(value)})`, note: `${t.symbol || "value token"}: lets the contract pull msg.value` },
      { contract_address: to, entry_point: "__evm_call_value", calldata: [...F.evmCalldata(data), lo, hi].map(F.hex), label: `${A.signature(item)} with msg.value ${group(value)}`, note: "raw EVM calldata: Starknet calls carry no value" },
    ];
  }
  const typed = ctx.entries[A.signature(item)];
  if (typed) {
    const cd = rich.flatMap((v, i) => F.serde(types[i], typedValue(types[i], v)));
    return [{ contract_address: to, entry_point: typed, calldata: cd.map(F.hex), label: `${typed}(${item.inputs.map((p) => p.name || p.type).join(", ")})`, note: "typed entry point" }];
  }
  const data = A.encodeCall(item, rich.map((v, i) => evmValue(types[i], v)));
  return [{ contract_address: to, entry_point: "__evm_call", calldata: F.evmCalldata(data).map(F.hex), label: A.signature(item), note: "raw EVM calldata" }];
}

function callsView(ctx, calls, value) {
  return h("details", { class: "rawd" }, h("summary", null, calls.length > 1 ? `${calls.length} calls in one transaction` : "Calldata"),
    calls.map((c) => h("div", { class: "callv" }, h("div", null, h("code", null, c.entry_point), h("span", { class: "faint sm" }, ` on ${short(c.contract_address)} · ${c.note}`)),
      h("code", { class: "raw" }, `[${c.calldata.join(", ")}]`))));
}

/// Check a transaction against the current state (starknet_estimateFee,
/// SKIP_VALIDATE, no signature). { ok, text, fee } or null if the check is unavailable.
async function preflight(ctx, calls) {
  const s = ctx.signer;
  let nonce;
  try {
    nonce = await ctx.rpc.call("starknet_getNonce", ["pre_confirmed", s.address]).catch(() => ctx.rpc.call("starknet_getNonce", ["latest", s.address]));
  } catch (e) {
    return null;
  }
  const exec = [F.hex(calls.length)];
  for (const c of calls) exec.push(c.contract_address, F.snSelector(c.entry_point), F.hex(c.calldata.length), ...c.calldata);
  const zero = { max_amount: "0x0", max_price_per_unit: "0x0" };
  const tx = {
    type: "INVOKE", version: "0x100000000000000000000000000000003", sender_address: s.address, calldata: exec, signature: [], nonce,
    resource_bounds: { l1_gas: zero, l2_gas: zero, l1_data_gas: zero }, tip: "0x0", paymaster_data: [], account_deployment_data: [],
    nonce_data_availability_mode: "L1", fee_data_availability_mode: "L1",
  };
  try {
    const r = await ctx.rpc.call("starknet_estimateFee", [[tx], ["SKIP_VALIDATE"], "latest"]);
    const f = r && r[0];
    const fee = f ? `${units(BigInt(f.overall_fee), 18)} ${f.unit === "WEI" ? "ETH" : "STRK"}` : null;
    return { ok: true, fee };
  } catch (e) {
    const text = errorText(e);
    const data = F.revertData(text);
    if (data) return { ok: false, text: A.decodeRevert(ctx.abi, data).text };
    if (F.isInvalid(text)) return { ok: false, text: "invalid (EVM INVALID opcode or failed assertion)" };
    if (e.code === 41 || e.code === 40) return { ok: false, text: shortErr(text) };
    return null;
  }
}

function shortErr(t) {
  return t.length > 300 ? t.slice(0, 300) + "…" : t;
}

async function send(ctx, calls, out) {
  const plain = calls.map(({ contract_address, entry_point, calldata }) => ({ contract_address, entry_point, calldata }));
  let hash;
  const wait = h("p", { class: "faint sm" }, ctx.signer.kind === "dev" ? "Signing with the devnet account…" : "Waiting for the wallet…");
  out.append(wait);
  try {
    hash = await ctx.signer.execute(plain);
  } catch (e) {
    wait.remove();
    const text = errorText(e);
    const data = F.revertData(text);
    out.append(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Not sent"), data ? h("span", null, "the signer's check reverts with") : null, h("code", null, data ? A.decodeRevert(ctx.abi, data).text : shortErr(e.message || text))));
    return;
  }
  wait.remove();
  out.append(txTracker(ctx, hash));
}

function txTracker(ctx, hash) {
  const link = explorerLink(ctx, "tx", hash);
  const status = h("span", { class: "pill pending" }, "Received");
  const body = h("div", { class: "txbody" });
  const el = h("div", { class: "tx" }, h("div", { class: "txhead" }, status, link ? h("a", { class: "mono", href: link, target: "_blank", rel: "noopener" }, short(F.hex64(hash))) : h("span", { class: "mono" }, short(F.hex64(hash))), copyBtn(F.hex64(hash), "transaction hash")), body);
  const t0 = Date.now();
  const poll = async () => {
    let r;
    try {
      r = await ctx.rpc.call("starknet_getTransactionReceipt", [hash]);
    } catch (e) {
      if (Date.now() - t0 > 10 * 60 * 1000) { status.textContent = "Not found after 10 min"; return; }
      setTimeout(poll, 1500);
      return;
    }
    const ok = r.execution_status === "SUCCEEDED";
    status.className = `pill ${ok ? "ok" : "bad"}`;
    status.textContent = ok ? `Succeeded · ${String(r.finality_status || "").replace(/_/g, " ").toLowerCase()}` : "Reverted";
    const parts = [];
    if (!ok) {
      const data = F.revertData(r.revert_reason || "");
      parts.push(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Reverted"), h("code", null, data ? A.decodeRevert(ctx.abi, data).text : shortErr(r.revert_reason || ""))));
    }
    const fee = r.actual_fee ? `${units(BigInt(r.actual_fee.amount), 18)} ${r.actual_fee.unit === "WEI" ? "ETH" : "STRK"}` : "";
    parts.push(h("p", { class: "faint sm" }, `Block ${r.block_number !== undefined ? group(BigInt(r.block_number)) : "pending"}${fee ? ` · fee ${fee}` : ""}`));
    const evs = (r.events || []).filter((e) => same(e.from_address, ctx.cfg.address));
    if (evs.length) parts.push(h("div", { class: "evs" }, h("h4", null, `${evs.length} ${evs.length === 1 ? "event" : "events"}`), evs.map((e) => eventView(ctx, e))));
    body.replaceChildren(...parts);
    document.dispatchEvent(new CustomEvent("hd:tx", { detail: r }));
    if (r.finality_status && r.finality_status !== "ACCEPTED_ON_L1" && r.finality_status !== "ACCEPTED_ON_L2" && Date.now() - t0 < 10 * 60 * 1000) setTimeout(poll, 3000);
  };
  poll();
  return el;
}

// ---------------------------------------------------------------- events

function decodeEvent(ctx, e) {
  const topics = F.topicsOf(e.keys.map(BigInt));
  let data;
  try {
    data = F.decodeBytes(e.data.map(BigInt));
  } catch (err) {
    data = null;
  }
  const d = data ? A.decodeLog(ctx.abi, topics, data) : null;
  return { topics, data, d };
}

function eventView(ctx, e, extra) {
  const { topics, data, d } = decodeEvent(ctx, e);
  const head = h("div", { class: "evh" }, h("span", { class: "evn" }, d ? d.item.name : "Unknown event"), extra || null);
  const el = h("div", { class: "ev" }, head);
  if (d) {
    el.append(h("dl", { class: "evargs" }, d.args.map((a) => [
      h("dt", null, a.name || "", a.indexed ? h("span", { class: "idx", title: "indexed" }, "indexed") : null, h("span", { class: "ty" }, A.display(a.param))),
      h("dd", null, a.hashed ? h("span", { class: "mono", title: "Indexed dynamic values are stored as their keccak256 hash" }, "hash ", short(a.value)) : valueView(ctx, a.type, a.value, amountHint(ctx, d.item.name, a.name))),
    ])));
  }
  el.append(h("details", { class: "rawd" }, h("summary", null, "Raw log"),
    h("div", { class: "rawlog" }, topics.map((t, i) => h("div", null, h("span", { class: "faint" }, `topic${i} `), h("code", null, A.toHex(t)))),
      h("div", null, h("span", { class: "faint" }, "data "), h("code", null, data ? A.toHex(data) : "(not hyperdrive's [len, chunks] layout)")),
      h("div", null, h("span", { class: "faint" }, "Starknet keys "), h("code", null, `[${e.keys.join(", ")}]`)))));
  return el;
}

function eventsTab(ctx) {
  const box = document.getElementById("x-events");
  const events = ctx.abi.filter((i) => i.type === "event" && !i.anonymous);
  const sel = h("select", { "aria-label": "Event" }, h("option", { value: "" }, "All events"), events.map((ev) => h("option", { value: A.toHex(A.eventTopic(ev)) }, `${ev.name}(${ev.inputs.map((p) => A.display(p)).join(",")})`)));
  const q = h("input", { type: "search", placeholder: "Filter by value or address", "aria-label": "Filter events" });
  const live = h("input", { type: "checkbox", id: "x-live-ev" });
  const status = h("span", { class: "faint sm", "aria-live": "polite" });
  const list = h("div", { class: "evlist" });
  const more = h("button", { type: "button", class: "btn sm" }, "Load older");
  box.replaceChildren(
    h("p", { class: "muted sm intro" }, "The contract's logs, decoded with its Solidity ABI. hyperdrive keeps the EVM log layout on Starknet, so general Starknet explorers show these as raw felts."),
    h("div", { class: "fhead" }, sel, h("label", { class: "search" }, q), h("label", { class: "chk" }, live, " Live"), status), list, h("div", { class: "factions" }, more));

  const head0 = ctx.cfg.deploy_block ?? 0;
  let rows = [];
  let lo = null; // lowest block scanned
  let hi = null; // highest block scanned
  let timer = null;
  const times = new Map();

  const fetchRange = async (from, to, topic) => {
    const filter = { from_block: { block_number: from }, to_block: to === null ? "latest" : { block_number: to }, address: ctx.cfg.address, chunk_size: 100 };
    if (topic) filter.keys = F.topicKeys(A.fromHex(topic)).map((k) => [k]);
    const out = [];
    let token;
    for (let i = 0; i < 20; i++) {
      if (token) filter.continuation_token = token;
      const r = await ctx.rpc.call("starknet_getEvents", [filter]);
      out.push(...r.events);
      token = r.continuation_token;
      if (!token) break;
    }
    return { events: out, truncated: !!token };
  };

  const blockTimes = async (nums) => {
    const need = [...new Set(nums)].filter((n) => !times.has(n)).slice(0, 60);
    if (!need.length) return;
    const res = await ctx.rpc.batch(need.map((n) => ["starknet_getBlockWithTxHashes", [{ block_number: n }]]));
    need.forEach((n, i) => { if (!(res[i] instanceof Error) && res[i]) times.set(n, res[i].timestamp); });
  };

  const render = () => {
    const term = q.value.trim().toLowerCase();
    const shown = rows.filter((r) => !term || r.search.includes(term));
    list.replaceChildren(...(shown.length ? shown.map((r) => r.el) : [h("p", { class: "empty" }, rows.length ? "No events match the filter." : "No events in the scanned blocks.")]));
    const span = lo !== null ? `blocks ${group(BigInt(lo))} to ${group(BigInt(hi))}` : "";
    status.textContent = `${shown.length} of ${rows.length} events${span ? ", " + span : ""}`;
    more.hidden = lo === null || lo <= head0;
  };

  const rowOf = (e) => {
    const t = times.get(e.block_number);
    const when = h("span", { class: "faint sm when", title: t ? new Date(t * 1000).toISOString() : "" }, t ? relTime(t) : "");
    const txl = explorerLink(ctx, "tx", e.transaction_hash);
    const meta = h("span", { class: "evmeta" }, h("span", { class: "faint sm" }, `block ${group(BigInt(e.block_number ?? 0))}`), when,
      txl ? h("a", { class: "mono sm", href: txl, target: "_blank", rel: "noopener", title: e.transaction_hash }, "tx " + short(F.hex64(e.transaction_hash))) : h("span", { class: "mono sm" }, "tx " + short(F.hex64(e.transaction_hash))));
    const el = eventView(ctx, e, meta);
    const { d } = decodeEvent(ctx, e);
    const search = [d ? d.item.name : "", ...(d ? d.args.map((a) => (a.type.kind === "address" ? A.checksum(BigInt(a.value)) : A.fmtPlain(a.type, a.value))) : []), e.transaction_hash].join(" ").toLowerCase();
    return { el, search, e, when };
  };

  const add = async (evs, front) => {
    // getEvents returns oldest first; show newest first.
    const newest = evs.slice().reverse();
    const fresh = newest.map(rowOf);
    rows = front ? [...fresh, ...rows] : [...rows, ...fresh];
    render();
    await blockTimes(newest.map((e) => e.block_number));
    for (const r of fresh) {
      const t = times.get(r.e.block_number);
      if (t) {
        r.when.textContent = relTime(t);
        r.when.title = new Date(t * 1000).toISOString();
      }
    }
  };

  const loadOlder = async () => {
    more.disabled = true;
    status.textContent = "Loading…";
    try {
      if (hi === null) hi = Number(await ctx.rpc.call("starknet_blockNumber", []));
      let to = lo === null ? hi : lo - 1;
      let window = 2000;
      let got = [];
      while (to >= head0 && got.length < 25) {
        const from = Math.max(head0, to - window + 1);
        const r = await fetchRange(from, to, sel.value);
        got = got.concat(r.events);
        lo = from;
        to = from - 1;
        window = Math.min(window * 4, 500000);
        if (r.truncated) break;
      }
      await add(got, false);
    } catch (e) {
      status.textContent = `Could not load events: ${e.message}`;
    } finally {
      more.disabled = false;
    }
    render();
  };

  let busy = false;
  const refresh = async () => {
    if (busy || hi === null) return;
    busy = true;
    try {
      const head = Number(await ctx.rpc.call("starknet_blockNumber", []));
      if (head > hi) {
        const r = await fetchRange(hi + 1, head, sel.value);
        hi = head;
        if (r.events.length) await add(r.events, true);
        else render();
      }
    } catch (e) { /* next tick */ }
    busy = false;
  };
  const poll = async () => {
    await refresh();
    if (live.checked) timer = setTimeout(poll, 6000);
  };

  more.addEventListener("click", loadOlder);
  q.addEventListener("input", render);
  sel.addEventListener("change", () => {
    rows = [];
    lo = null;
    hi = null;
    loadOlder();
  });
  live.addEventListener("change", () => {
    clearTimeout(timer);
    if (live.checked) poll();
  });
  document.addEventListener("hd:tx", refresh);
  loadOlder();
}

// Start once every module-level constant above is defined.
const cfgEl = document.getElementById("hd-contract");
if (cfgEl) main(JSON.parse(cfgEl.textContent)).catch((e) => console.error(e));
