// Ethereum Attestation Service app (/apps/eas/), laid out like easscan.org:
// the attestations, schemas and timestamps on the network, read from EAS's
// Attested, Revoked and Timestamped logs and SchemaRegistry's Registered
// logs (eth_getLogs through the shim), with getAttestation and getSchema
// for the details. Views (hash routes):
//   #/                      home: counts, recent attestations and schemas
//   #/attestations          every attestation, newest first
//   #/attestation/<uid>     decoded data, attester, recipient, status; revoke
//   #/schemas               every schema
//   #/schema/<uid>          fields, resolver, revocable, its attestations; name it
//   #/schemas/new           register a schema (field builder)
//   #/attest[/<schema uid>] make an attestation (form from the schema's fields)
//   #/address/<address>     attestations made and received
//   #/timestamp             timestamp a piece of data
// Each action is one wallet transaction:
//   register   SchemaRegistry.register(schema, resolver, revocable)
//   attest     EAS.attest((schema, (recipient, expirationTime, revocable, refUID, data, 0)))
//   revoke     EAS.revoke((schema, (uid, 0)))
//   timestamp  EAS.timestamp(data)
// Delegated (EIP-712 signed) and off-chain attestations need an Ethereum key:
// not offered.

import { Contract, getAddress, isAddress, isHexString, ZeroAddress, ZeroHash, namehash } from "ethers";
import {
  h, ethersOf, account, emptyState, connectButton, dataTable, skeleton, tiles, panel, input, select, runBatch, callOf, errText, addrView, short, group, duration,
  disabledWhy, help, confirmDialog, toEvm, copyBtn,
} from "./common.js";
import * as L from "./eas-lib.js";

const lc = (a) => String(a || "").toLowerCase();
const same = (a, b) => lc(a) === lc(b);
const PAGE = 50;
const EXPIRY = [["0", "Never"], ["3600", "In 1 hour"], ["86400", "In 1 day"], ["604800", "In 7 days"], ["2592000", "In 30 days"], ["31536000", "In 1 year"]];
const ENS_ABI = ["function resolver(bytes32 node) view returns (address)"];
const RESOLVER_ABI = ["function addr(bytes32 node) view returns (address)"];

export async function mount(box, env) {
  const S = new Eas(env);
  const stats = h("div", { class: "eas-stats" });
  const status = h("p", { class: "faint sm eas-status" });
  const nav = h("nav", { class: "xtabs eas-nav", "aria-label": "EAS" });
  const view = h("div", { class: "eas-view" });
  box.replaceChildren(stats, status, nav, view);

  let seq = 0, busy = 0;
  S.onBusy = (on) => { busy += on ? 1 : -1; box.setAttribute("aria-busy", busy > 0 ? "true" : "false"); };
  const route = async () => {
    const my = ++seq;
    S.onBusy(true);
    const r = parseRoute(location.hash);
    const me = S.me();
    nav.replaceChildren(...[["#/", "Home", r.view === "home"], ["#/attestations", "Attestations", r.view === "attestations" || r.view === "attestation"],
      ["#/schemas", "Schemas", ["schemas", "schema", "new"].includes(r.view)], ["#/attest", "Make attestation", r.view === "attest"], ["#/timestamp", "Timestamp", r.view === "timestamp"],
      me ? [`#/address/${me}`, "Your attestations", r.view === "address" && same(r.address, me)] : null].filter(Boolean)
      .map(([href, t, on]) => h("a", { href, "aria-current": on ? "page" : null }, t)));
    renderStats(S, stats);
    let el;
    try {
      if (S.error && !S.loaded) el = h("p", { class: "note err" }, `Could not read EAS's logs: ${S.error}`);
      else if (r.view === "attestations") el = await attestationsView(S);
      else if (r.view === "attestation") el = await attestationView(S, r.uid);
      else if (r.view === "schemas") el = await schemasView(S);
      else if (r.view === "schema") el = await schemaView(S, r.uid);
      else if (r.view === "new") el = await registerView(S);
      else if (r.view === "attest") el = await attestView(S, r.schema);
      else if (r.view === "address") el = await addressView(S, r.address);
      else if (r.view === "timestamp") el = await timestampView(S);
      else el = await homeView(S);
    } catch (e) {
      el = h("p", { class: "note err" }, errText(e, L.IFACE));
    }
    if (my === seq) view.replaceChildren(el);
    S.onBusy(false);
  };
  S.onChange = route;
  window.addEventListener("hashchange", () => { route(); window.scrollTo({ top: box.offsetTop - 80 }); });
  env.onAccount(() => route());
  view.replaceChildren(skeleton("table", 6));
  status.textContent = "Reading EAS's logs…";
  await S.load(status);
  await route();
}

function parseRoute(hash) {
  const p = (hash || "").replace(/^#\/?/, "").split("/").filter(Boolean);
  const hex32 = (x) => (x && isHexString(x, 32) ? x.toLowerCase() : null);
  if (p[0] === "attestations") return { view: "attestations" };
  if (p[0] === "attestation" && hex32(p[1])) return { view: "attestation", uid: hex32(p[1]) };
  if (p[0] === "schemas" && p[1] === "new") return { view: "new" };
  if (p[0] === "schemas") return { view: "schemas" };
  if (p[0] === "schema" && hex32(p[1])) return { view: "schema", uid: hex32(p[1]) };
  if (p[0] === "attest") return { view: "attest", schema: hex32(p[1]) };
  if (p[0] === "address" && p[1] && isAddress(p[1])) return { view: "address", address: getAddress(p[1].toLowerCase()) };
  if (p[0] === "timestamp") return { view: "timestamp" };
  return { view: "home" };
}

// ---------------------------------------------------------------- the index

class Eas {
  constructor(env) {
    this.env = env;
    const c = env.cfg.eas;
    this.addr = getAddress(c.evm);
    this.from = c.deploy_block || 0;
    this.eas = new Contract(this.addr, L.EAS_ABI, ethersOf(env));
    this.regCfg = env.cfg.registry;
    this.reg = null;
    this.ens = env.cfg.ens && env.cfg.ens.registry ? new Contract(getAddress(env.cfg.ens.registry.evm), ENS_ABI, ethersOf(env)) : null;
    this.attestations = [];
    this.schemas = [];
    this.timestamps = [];
    this.byUid = new Map();
    this.schemaIndex = new Map();
    this.atts = new Map(); // uid -> getAttestation result
    this.records = new Map(); // schema uid -> getSchema result
    this.names = new Map();
    this.now = BigInt(Math.floor(Date.now() / 1000));
    this.loaded = false;
    this.txs = h("div", { class: "txlist" });
  }

  me() {
    const a = account(this.env);
    return a ? getAddress(a) : null;
  }

  async registry() {
    if (this.reg) return this.reg;
    let a = this.regCfg && this.regCfg.evm;
    if (!a) a = await this.eas.getSchemaRegistry();
    this.reg = new Contract(getAddress(a), L.REGISTRY_ABI, ethersOf(this.env));
    this.regFrom = (this.regCfg && this.regCfg.deploy_block) || this.from;
    return this.reg;
  }

  /// Read the logs of EAS and SchemaRegistry; the views keep the previous index until the new one is complete.
  async load(status) {
    this.status = status || this.status;
    if (this.onBusy) this.onBusy(true);
    try {
      const reg = await this.registry();
      const logs = (address, from) => this.env.shim.request({ method: "eth_getLogs", params: [{ address, fromBlock: "0x" + Number(from).toString(16), toBlock: "latest" }] })
        .then((r) => r.map((l) => ({ topics: l.topics, data: l.data, blockNumber: Number(l.blockNumber), index: Number(l.logIndex), transactionHash: l.transactionHash })));
      const [el, rl, block] = await Promise.all([logs(this.addr, this.from), logs(reg.target, this.regFrom), ethersOf(this.env).getBlock("latest")]);
      const ix = L.indexLogs(el, rl);
      if (block) this.now = BigInt(block.timestamp);
      this.attestations = ix.attestations.reverse();
      this.schemas = ix.schemas;
      this.schemaIndex = new Map(ix.schemas.map((s, i) => [lc(s.uid), i + 1]));
      this.timestamps = ix.timestamps.reverse();
      this.byUid = new Map(this.attestations.map((a) => [lc(a.uid), a]));
      this.atts.clear();
      // Schema names: attestations under the naming schema.
      const named = this.attestations.filter((a) => same(a.schema, L.NAME_SCHEMA_UID) && !a.revoked).slice(0, 200);
      const dec = new Map();
      await Promise.all(named.map(async (a) => { const x = await this.att(a.uid).catch(() => null); if (x) dec.set(a.uid, x); }));
      this.names = new Map([...L.schemaNames(named, dec)].map(([k, v]) => [lc(k), v]));
      this.loaded = true;
      this.error = null;
      if (status) status.replaceChildren(`Read from ${group(el.length + rl.length)} EAS and SchemaRegistry event${el.length + rl.length === 1 ? "" : "s"}, up to block ${block ? group(block.number) : "latest"}. `,
        h("button", { type: "button", class: "lnk", onclick: () => this.refresh() }, "Refresh"));
    } catch (e) {
      this.error = errText(e, L.IFACE);
      if (status) status.replaceChildren(h("span", { class: "vbad" }, `Could not read EAS's logs: ${this.error}. `), h("button", { type: "button", class: "lnk", onclick: () => this.refresh() }, "Retry"));
    } finally {
      if (this.onBusy) this.onBusy(false);
    }
  }

  refresh() {
    this.queue = (this.queue || Promise.resolve()).then(async () => {
      await this.load(this.status);
      if (this.onChange) await this.onChange();
    });
    return this.queue;
  }

  /// getAttestation(uid) as a plain object (cached until the next load), or null when there is none.
  async att(uid) {
    const k = lc(uid);
    if (this.atts.has(k)) return this.atts.get(k);
    const a = await this.eas.getAttestation(uid);
    const r = a.uid === ZeroHash ? null : { uid: a.uid, schema: a.schema, time: a.time, expirationTime: a.expirationTime, revocationTime: a.revocationTime, refUID: a.refUID,
      recipient: getAddress(a.recipient), attester: getAddress(a.attester), revocable: a.revocable, data: a.data };
    if (r) this.atts.set(k, r);
    return r;
  }

  /// getSchema(uid) with its parsed fields, or null when it is not registered.
  async schema(uid) {
    const k = lc(uid);
    if (this.records.has(k)) return this.records.get(k);
    const reg = await this.registry();
    const s = await reg.getSchema(uid);
    if (s.uid === ZeroHash) return null;
    let fields = null, bad = null;
    try { fields = L.parseSchema(s.schema); } catch (e) { bad = e.message; }
    const r = { uid: s.uid, resolver: getAddress(s.resolver), revocable: s.revocable, schema: s.schema, fields, bad };
    this.records.set(k, r);
    return r;
  }

  schemaTitle(uid) {
    const n = this.schemaIndex.get(lc(uid));
    const name = this.names.get(lc(uid));
    return name ? `${name}${n ? ` (#${n})` : ""}` : n ? `Schema #${n}` : `Schema ${short(uid)}`;
  }

  /// When an attestation is no longer valid, in words, or null.
  state(a) {
    if (a.revocationTime > 0n) return "revoked";
    if (a.expirationTime > 0n && a.expirationTime <= this.now) return "expired";
    return "valid";
  }

  async send(out, label, calls, opts = {}) {
    const rc = await runBatch(this.env, out, label, calls, L.IFACE, opts);
    if (rc) await this.refresh();
    return rc;
  }
}

// ---------------------------------------------------------------- pieces

const dateText = (sec) => (BigInt(sec) === 0n ? "-" : new Date(Number(sec) * 1000).toISOString().slice(0, 16).replace("T", " ") + " UTC");
const ago = (S, sec) => { const d = S.now - BigInt(sec); return d <= 0n ? "just now" : `${duration(d)} ago`; };
const uidLink = (uid, kind = "attestation") => h("a", { class: "mono", href: `#/${kind}/${lc(uid)}` }, short(uid));
const uidFull = (uid, label) => h("span", { class: "eas-uid" }, h("span", { class: "mono" }, uid), copyBtn(uid, label));

function who(S, a) {
  if (!a || a === ZeroAddress) return h("span", { class: "faint" }, "no recipient");
  const me = S.me();
  return h("span", { class: "eas-who" }, h("a", { href: `#/address/${a}`, class: "mono" }, me && same(a, me) ? "you" : short(a)), copyBtn(a, "address"));
}

function statePill(st) {
  return h("span", { class: `pill ${st === "valid" ? "ok" : st === "revoked" ? "bad" : "pending"}` }, st === "valid" ? "Valid" : st === "revoked" ? "Revoked" : "Expired");
}

function schemaCell(S, uid) {
  return h("a", { href: `#/schema/${lc(uid)}`, class: "eas-sch" }, S.schemaTitle(uid));
}

const COLS = {
  UID: { label: "UID", role: "pri" }, Schema: { label: "Schema" }, From: { label: "From" }, To: { label: "To" }, Age: { label: "Age", num: true }, Status: { label: "Status", role: "tag" },
  Fields: { label: "Fields", role: "wide" }, Attestations: { label: "Attestations", num: true }, Data: { label: "Data", role: "pri" }, Time: { label: "Time", num: true },
  Transaction: { label: "Transaction", role: "lo" }, Revocable: { label: "Revocable", role: "lo-md" }, Field: { label: "Field", role: "pri" }, Type: { label: "Type" }, Value: { label: "Value", role: "wide" },
};
function table(head, rows, empty) {
  return dataTable(head.map((t) => COLS[t] || t), rows, { tableCls: "eas-t", empty });
}

/// Rows of attestations (reads getAttestation for each shown).
async function attRows(S, list) {
  const shown = list.slice(0, PAGE);
  const full = await Promise.all(shown.map((a) => S.att(a.uid).catch(() => null)));
  return shown.map((a, i) => {
    const x = full[i];
    return h("tr", null,
      h("td", null, uidLink(a.uid)),
      h("td", null, schemaCell(S, a.schema)),
      h("td", null, who(S, a.attester)),
      h("td", null, who(S, a.recipient)),
      h("td", null, x ? statePill(S.state(x)) : a.revoked ? statePill("revoked") : "-"),
      h("td", null, x ? h("span", { title: dateText(x.time) }, ago(S, x.time)) : "-"));
  });
}
async function attTable(S, list, empty) {
  const t = table(["UID", "Schema", "From", "To", "Status", "Age"], await attRows(S, list), empty);
  return list.length > PAGE ? h("div", null, t, h("p", { class: "faint sm" }, `Showing the latest ${PAGE} of ${group(list.length)}.`)) : t;
}

function fieldChips(fields, raw) {
  if (!fields) return h("span", { class: "mono sm" }, raw);
  return h("span", { class: "eas-fields" }, fields.map((f) => h("span", { class: "eas-f" }, h("span", { class: "eas-ft" }, f.type), " ", h("b", null, f.name))));
}

async function schemaRows(S, list) {
  const recs = await Promise.all(list.map((s) => S.schema(s.uid).catch(() => null)));
  const counts = new Map();
  for (const a of S.attestations) counts.set(lc(a.schema), (counts.get(lc(a.schema)) || 0) + 1);
  return list.map((s, i) => h("tr", null,
    h("td", null, h("a", { href: `#/schema/${lc(s.uid)}` }, h("b", null, S.schemaTitle(s.uid))), h("div", { class: "mono faint sm" }, short(s.uid))),
    h("td", null, recs[i] ? fieldChips(recs[i].fields, recs[i].schema) : h("span", { class: "faint" }, "unreadable")),
    h("td", null, recs[i] ? (recs[i].revocable ? "yes" : "no") : "-"),
    h("td", null, group(counts.get(lc(s.uid)) || 0))));
}

function renderStats(S, el) {
  const attesters = new Set(S.attestations.map((a) => lc(a.attester)));
  // Counters at 0 stay hidden.
  const t = [
    S.attestations.length ? ["Total attestations", group(S.attestations.length)] : null,
    S.schemas.length ? ["Total schemas", group(S.schemas.length)] : null,
    attesters.size ? ["Unique attesters", group(attesters.size)] : null,
    S.timestamps.length ? ["Timestamped", group(S.timestamps.length)] : null,
  ].filter(Boolean);
  el.replaceChildren(...(t.length ? [tiles(t)] : []));
}

function txPanel(S) {
  const p = panel("Transactions", S.txs);
  p.classList.add("app-txs");
  return p;
}

/// A form: fields, a preview, a button whose `render()` says if it is off and why.
/// render() -> { label, block (string: why; true: off without text), preview }
function form({ fields, render, submit, noWallet }) {
  const btn = h("button", { type: "submit", class: "btn primary eas-btn" }, "…");
  const prev = h("div", { class: "eas-prev" });
  const acts = h("div", { class: "eas-acts" }, btn);
  const f = h("form", { class: "eas-form", novalidate: true }, ...fields.map((x) => x.wrap || x), prev, acts);
  let n = 0;
  const update = async () => {
    const my = ++n;
    let r;
    try { r = await render(); } catch (e) { r = { label: "…", block: e.message }; }
    if (my !== n) return;
    btn.textContent = r.label;
    prev.replaceChildren(...(r.preview ? [r.preview] : []));
    disabledWhy(btn, noWallet() ? "Connect a wallet first." : typeof r.block === "string" ? r.block : null);
    if (r.block === true) btn.disabled = true;
  };
  f.addEventListener("input", update);
  f.addEventListener("change", update);
  f.addEventListener("submit", async (e) => {
    e.preventDefault();
    if (btn.disabled) return;
    btn.disabled = true;
    try { await submit(); } finally { update(); }
  });
  f.update = update;
  update();
  return f;
}

function preview(rows) {
  return h("dl", { class: "eas-dl" }, rows.filter(Boolean).flatMap(([k, v]) => [h("dt", null, k), h("dd", null, v)]));
}

function check(label, checked, hint) {
  const id = `eas-c${Math.random().toString(36).slice(2, 8)}`;
  const el = h("input", { type: "checkbox", id });
  el.checked = checked;
  return { el, wrap: h("div", { class: "fld" }, h("label", { class: "eas-check", for: id }, el, h("span", null, label), hint ? h("span", { class: "faint sm" }, hint) : null)) };
}

const delegatedNote = () => h("p", { class: "faint sm eas-note" }, "Delegated (signed) and off-chain attestations ", help("delegated-attestation"),
  " need an EIP-712 signature from an Ethereum key, which a Starknet account cannot make. This app makes on-chain attestations from your account.");

// ---------------------------------------------------------------- home

async function homeView(S) {
  const me = S.me();
  const intro = h("div", { class: "eas-intro" },
    h("p", { class: "muted" }, "EAS records attestations: statements one account makes about another account or about a piece of data, under a schema that says which fields they carry. ",
      help("attestation"), " Anyone can register a schema, attest under it, and revoke what they attested if the schema allows."),
    h("div", { class: "eas-cta" }, h("a", { class: "btn primary sm", href: "#/attest" }, "Make attestation"), h("a", { class: "btn sm", href: "#/schemas/new" }, "Register schema"),
      h("a", { class: "btn sm", href: "#/timestamp" }, "Timestamp data")));
  if (!S.attestations.length && !S.schemas.length) {
    return h("div", null, intro, emptyState({ icon: "inbox", title: "No schemas or attestations on this network yet",
      text: "Register the first schema, then attest under it.", action: [{ label: "Register schema", href: "#/schemas/new" }, me ? null : connectButton()] }));
  }
  const recentS = [...S.schemas].reverse().slice(0, 8);
  return h("div", null, intro,
    h("div", { class: "eas-home" },
      panel("Recent attestations", await attTable(S, S.attestations.slice(0, 10), h("p", { class: "muted sm" }, "No attestations yet.")),
        S.attestations.length > 10 ? h("p", { class: "sm" }, h("a", { href: "#/attestations" }, `All ${group(S.attestations.length)} attestations`)) : null),
      panel("Recent schemas", table(["UID", "Fields", "Revocable", "Attestations"], await schemaRows(S, recentS), h("p", { class: "muted sm" }, "No schemas yet.")),
        S.schemas.length > 8 ? h("p", { class: "sm" }, h("a", { href: "#/schemas" }, `All ${group(S.schemas.length)} schemas`)) : null)));
}

async function attestationsView(S) {
  return h("div", null, h("div", { class: "eas-head" }, h("h2", null, "Attestations"), h("a", { class: "btn primary sm", href: "#/attest" }, "Make attestation")),
    panel("Attestations", await attTable(S, S.attestations, emptyState({ title: "No attestations yet", action: { label: "Make attestation", href: "#/attest" } }))));
}

async function schemasView(S) {
  const list = [...S.schemas].reverse();
  return h("div", null, h("div", { class: "eas-head" }, h("h2", null, "Schemas"), h("a", { class: "btn primary sm", href: "#/schemas/new" }, "Register schema")),
    panel("Schemas", table(["UID", "Fields", "Revocable", "Attestations"], await schemaRows(S, list), emptyState({ title: "No schemas yet", action: { label: "Register schema", href: "#/schemas/new" } }))));
}

// ---------------------------------------------------------------- one schema

async function schemaView(S, uid) {
  const s = await S.schema(uid);
  if (!s) return emptyState({ title: "No schema with this UID", text: uid, action: { label: "All schemas", href: "#/schemas" } });
  const reg = S.schemas.find((x) => same(x.uid, uid));
  const atts = S.attestations.filter((a) => same(a.schema, uid));
  const me = S.me();
  const head = h("div", { class: "eas-head" },
    h("div", null, h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/schemas" }, "Schemas"), " / ", S.schemaTitle(uid)), h("h2", null, S.schemaTitle(uid))),
    h("a", { class: "btn primary sm", href: `#/attest/${lc(uid)}` }, "Attest with this schema"));
  const info = tiles([
    ["Schema UID", uidFull(s.uid, "schema UID")],
    ["Schema resolver", s.resolver === ZeroAddress ? "none" : addrView(S.env, s.resolver, "resolver address")],
    ["Revocable", s.revocable ? "yes" : "no"],
    ["Registered by", reg ? who(S, reg.registerer) : "-"],
    ["Attestations", group(atts.length)],
  ], { cols: 3 });
  const fields = panel("Fields", s.fields ? table(["Field", "Type"], s.fields.map((f) => h("tr", null, h("td", null, h("b", null, f.name)), h("td", { class: "mono" }, f.type))), "No fields: attestations under it carry no data.")
    : h("p", { class: "note err" }, `The schema string does not parse (${s.bad}): `, h("span", { class: "mono" }, s.schema)),
  h("p", { class: "faint sm" }, "Schema string: ", h("span", { class: "mono" }, s.schema || "(empty)")));
  // Naming: attest a name under the naming schema, when it is registered.
  let naming = null;
  const nameRec = await S.schema(L.NAME_SCHEMA_UID).catch(() => null);
  if (nameRec && !same(uid, L.NAME_SCHEMA_UID)) {
    const nf = input({ label: "Name", placeholder: "Rating", value: "" });
    const out = h("div", null);
    naming = panel("Name this schema", h("p", { class: "muted sm" }, "Names come from attestations under EAS's naming schema (bytes32 schemaId, string name); the latest one wins. Anyone can name a schema."),
      form({ fields: [nf], noWallet: () => !me,
        render: () => ({ label: "Attest name", block: nf.el.value.trim() ? null : "Enter a name." }),
        submit: async () => {
          const data = L.encodeData(L.parseSchema(L.NAME_SCHEMA), [uid, nf.el.value.trim()]);
          await S.send(S.txs, `name ${S.schemaTitle(uid)}`, [await callOf(S.eas, "attest", [{ schema: L.NAME_SCHEMA_UID, data: { recipient: ZeroAddress, expirationTime: 0n, revocable: true, refUID: ZeroHash, data, value: 0n } }],
            `EAS.attest(naming schema, "${nf.el.value.trim()}")`)], { done: "Named." });
        } }), out);
  }
  return h("div", null, head, info, fields, panel(`Attestations under this schema`, await attTable(S, atts, emptyState({ title: "No attestations under this schema yet", action: { label: "Attest with this schema", href: `#/attest/${lc(uid)}` } }))),
    naming, naming ? txPanel(S) : null);
}

// ---------------------------------------------------------------- register a schema

async function registerView(S) {
  const me = S.me();
  const rows = h("div", { class: "eas-rows" });
  const fields = [];
  const addRow = (type = "string", name = "") => {
    const id = Math.random().toString(36).slice(2, 8);
    const nameEl = h("input", { type: "text", id: `n${id}`, value: name || null, placeholder: "field name", autocomplete: "off", spellcheck: "false", class: "mono" });
    const typeEl = h("select", { id: `t${id}` }, L.FIELD_TYPES.map((t) => h("option", { value: t, selected: t === type ? "" : null }, t)));
    const rm = h("button", { type: "button", class: "btn sm eas-rm", "aria-label": "Remove this field" }, "Remove");
    const row = h("div", { class: "eas-row" },
      h("div", { class: "fld" }, h("label", { for: `n${id}` }, h("span", { class: "pn" }, "Field name")), nameEl),
      h("div", { class: "fld" }, h("label", { for: `t${id}` }, h("span", { class: "pn" }, "Type")), typeEl), rm);
    const f = { nameEl, typeEl, row };
    rm.addEventListener("click", () => { fields.splice(fields.indexOf(f), 1); row.remove(); frm.update(); });
    fields.push(f);
    rows.append(row);
    return f;
  };
  addRow("string", "");
  const add = h("button", { type: "button", class: "btn sm" }, "Add field");
  add.addEventListener("click", () => { addRow("string", "").nameEl.focus(); frm.update(); });
  const resolver = input({ label: "Schema resolver", hint: "optional contract address", placeholder: "0x... (none)", mono: true });
  const revocable = check("Revocable", true, "attestations under it can be revoked by their attester");
  const schemaOf = () => {
    const parts = fields.map((f) => ({ type: f.typeEl.value, name: f.nameEl.value.trim() })).filter((f) => f.name);
    return L.schemaString(L.parseSchema(L.schemaString(parts)));
  };
  const out = S.txs;
  const frm = form({
    fields: [h("div", { class: "fld" }, h("span", { class: "pn" }, "Fields"), rows, h("div", { class: "eas-acts" }, add)), resolver, revocable], noWallet: () => !me,
    render: async () => {
      const L1 = "Register schema";
      let schema;
      for (const f of fields) if (f.nameEl.value.trim() && !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(f.nameEl.value.trim())) return { label: L1, block: `"${f.nameEl.value.trim()}" is not a field name: letters, digits and _, not starting with a digit.` };
      try { schema = schemaOf(); } catch (e) { return { label: L1, block: e.message }; }
      if (!schema) return { label: L1, block: "Add at least one field with a name." };
      let res = ZeroAddress;
      if (resolver.el.value.trim()) { try { res = await toEvm(S.env, resolver.el.value); } catch (e) { return { label: L1, block: `Schema resolver: ${e.message}.` }; } }
      const uid = L.schemaUid(schema, res, revocable.el.checked);
      const exists = S.schemas.some((x) => same(x.uid, uid));
      return {
        label: L1, block: exists ? "This schema (the same fields, resolver and revocable flag) is already registered." : null,
        preview: h("div", null, preview([["Schema", h("span", { class: "mono" }, schema)], ["Schema UID", h("span", { class: "mono" }, uid)], ["Revocable", revocable.el.checked ? "yes" : "no"],
          ["Schema resolver", res === ZeroAddress ? "none" : res]]), exists ? h("p", { class: "sm" }, h("a", { href: `#/schema/${lc(uid)}` }, "Open the registered schema")) : null),
      };
    },
    submit: async () => {
      const schema = schemaOf();
      const res = resolver.el.value.trim() ? await toEvm(S.env, resolver.el.value) : ZeroAddress;
      const reg = await S.registry();
      const uid = L.schemaUid(schema, res, revocable.el.checked);
      const rc = await S.send(out, "register a schema", [await callOf(reg, "register", [schema, res, revocable.el.checked], `SchemaRegistry.register("${schema}", ${res === ZeroAddress ? "no resolver" : short(res)}, ${revocable.el.checked})`)],
        { done: `Registered as ${short(uid)}.`, next: { label: "Attest with it", href: `#/attest/${lc(uid)}` } });
      if (rc) location.hash = `#/schema/${lc(uid)}`;
    },
  });
  return h("div", null, h("div", { class: "eas-head" }, h("div", null, h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/schemas" }, "Schemas"), " / Register"), h("h2", null, "Register schema"))),
    h("div", { class: "eas-grid" }, panel("New schema", h("p", { class: "muted sm" }, "A schema is the list of fields attestations under it carry. ", help("schema"),
      " Its UID is the hash of the fields, the resolver and the revocable flag, so the same schema can be registered once."), frm), txPanel(S)));
}

// ---------------------------------------------------------------- make an attestation

async function resolveName(S, name) {
  if (!S.ens) throw new Error("ENS is not deployed on this network: enter an address");
  const node = namehash(name);
  const r = await S.ens.resolver(node);
  if (r === ZeroAddress) throw new Error(`${name} has no resolver`);
  const a = await new Contract(r, RESOLVER_ABI, ethersOf(S.env)).addr(node);
  if (a === ZeroAddress) throw new Error(`${name} has no address set`);
  return getAddress(a);
}

async function attestView(S, schemaUid) {
  const me = S.me();
  if (!S.schemas.length) return emptyState({ title: "No schema to attest under yet", text: "Register a schema first: it says which fields an attestation carries.", action: { label: "Register schema", href: "#/schemas/new" } });
  const opts = [...S.schemas].reverse().map((s) => [lc(s.uid), `${S.schemaTitle(s.uid)} · ${short(s.uid)}`]);
  const pick = select("Schema", schemaUid && !opts.some(([v]) => v === schemaUid) ? [[schemaUid, short(schemaUid)], ...opts] : opts);
  if (schemaUid) pick.el.value = schemaUid;
  pick.el.addEventListener("change", () => { location.hash = `#/attest/${pick.el.value}`; });
  const uid = pick.el.value;
  const s = await S.schema(uid);
  const head = h("div", { class: "eas-head" }, h("h2", null, "Make attestation"));
  if (!s) return h("div", null, head, pick.wrap, h("p", { class: "note err" }, "No schema with this UID is registered."));
  if (!s.fields) return h("div", null, head, pick.wrap, h("p", { class: "note err" }, `This schema's string does not parse (${s.bad}), so no form can be made for it.`));

  const recipient = input({ label: "Recipient", hint: S.ens ? "address or ENS name; empty for none" : "address; empty for none", placeholder: S.ens ? "0x... or name.eth" : "0x...", mono: true });
  let resolved = { text: null, addr: ZeroAddress, err: null };
  const resolveRecipient = async () => {
    const t = recipient.el.value.trim();
    if (t === resolved.text) return resolved;
    let r;
    if (!t) r = { text: t, addr: ZeroAddress, err: null };
    else if (/\.[a-z]+$/i.test(t) && !t.startsWith("0x")) {
      try { r = { text: t, addr: await resolveName(S, t.toLowerCase()), err: null, name: t.toLowerCase() }; } catch (e) { r = { text: t, addr: null, err: e.message }; }
    } else {
      try { r = { text: t, addr: await toEvm(S.env, t), err: null }; } catch (e) { r = { text: t, addr: null, err: `Recipient: ${e.message}` }; }
    }
    resolved = r;
    recipient.note.replaceChildren(...(r.name && r.addr ? [h("span", { class: "faint" }, `${r.name} resolves to `), h("span", { class: "mono" }, r.addr)] : []));
    return r;
  };
  const inputs = s.fields.map((f) => {
    if (f.type === "bool") return { f, ...check(f.name, false, "bool") };
    const arr = /\[\d*\]$/.test(f.type);
    const x = input({ label: f.name, hint: arr ? `${f.type}: comma separated` : f.type, placeholder: f.type === "address" ? "0x..." : f.type.startsWith("uint") || f.type.startsWith("int") ? "0" : f.type === "bytes32" ? "0x... or short text" : "",
      mono: /address|bytes/.test(f.type), inputmode: /^u?int\d*$/.test(f.type) ? "numeric" : null });
    return { f, ...x };
  });
  const expiry = select("Expiration", EXPIRY);
  const revocable = check("Revocable", s.revocable, s.revocable ? "you can revoke it later" : "this schema allows only attestations that cannot be revoked");
  revocable.el.disabled = !s.revocable;
  const ref = input({ label: "Referenced attestation", hint: "optional UID", placeholder: "0x...", mono: true });
  const values = () => inputs.map(({ f, el }) => {
    try { return L.parseValue(f.type, f.type === "bool" ? el.checked : el.value); } catch (e) { throw new Error(`${f.name} ${e.message}.`); }
  });
  const out = S.txs;
  const frm = form({
    fields: [...inputs.map((x) => x.wrap), recipient, expiry, revocable, ref], noWallet: () => !me,
    render: async () => {
      const L1 = "Make attestation";
      let data;
      try { data = L.encodeData(s.fields, values()); } catch (e) { return { label: L1, block: e.message }; }
      const r = await resolveRecipient();
      if (r.err) return { label: L1, block: r.err };
      const refText = ref.el.value.trim();
      if (refText) {
        if (!isHexString(refText, 32)) return { label: L1, block: "Referenced attestation: enter a UID (0x and 64 hex digits)." };
        const x = await S.att(refText).catch(() => null);
        if (!x) return { label: L1, block: "The referenced attestation does not exist." };
      }
      const exp = BigInt(expiry.el.value);
      return {
        label: L1, block: null,
        preview: preview([["Schema", S.schemaTitle(uid)], ["Recipient", r.addr === ZeroAddress ? "none" : r.name ? `${r.name} (${short(r.addr)})` : short(r.addr)],
          ["Expires", exp === 0n ? "never" : dateText(S.now + exp)], ["Revocable", revocable.el.checked ? "yes" : "no"], ["Encoded data", `${(data.length - 2) / 2} bytes`]]),
      };
    },
    submit: async () => {
      const r = await resolveRecipient();
      const data = L.encodeData(s.fields, values());
      const exp = BigInt(expiry.el.value);
      // The expiration is a time: from the latest block's, so it is in the future when the transaction lands.
      const latest = await ethersOf(S.env).getBlock("latest");
      const expirationTime = exp === 0n ? 0n : BigInt(latest ? latest.timestamp : S.now) + exp;
      const refUID = ref.el.value.trim() ? ref.el.value.trim().toLowerCase() : ZeroHash;
      let made = null;
      const rc = await S.send(out, `attest under ${S.schemaTitle(uid)}`, [await callOf(S.eas, "attest", [{ schema: uid, data: { recipient: r.addr, expirationTime, revocable: revocable.el.checked, refUID, data, value: 0n } }],
        `EAS.attest(${S.schemaTitle(uid)}, to ${r.addr === ZeroAddress ? "no recipient" : r.name || short(r.addr)})`)], {
        done: (rc2) => {
          for (const l of rc2.logs || []) { try { const ev = L.EAS_IFACE.parseLog(l); if (ev && ev.name === "Attested") made = ev.args.uid; } catch (e) { /* other logs */ } }
          return made ? `Attestation ${short(made)} made.` : "Attestation made.";
        },
      });
      if (rc && made) location.hash = `#/attestation/${lc(made)}`;
    },
  });
  return h("div", null, head, h("div", { class: "eas-grid" },
    panel("Attestation", pick.wrap, h("p", { class: "faint sm" }, fieldChips(s.fields, s.schema)), frm),
    h("div", null, panel("How it works", h("p", { class: "muted sm" }, "The attestation is stored on-chain by EAS with you as the attester. ", help("attester"),
      " Its data is the field values ABI-encoded in the schema's order. ", s.revocable ? "You can revoke it later from its page." : "This schema's attestations cannot be revoked."), delegatedNote()), txPanel(S))));
}

// ---------------------------------------------------------------- one attestation

async function attestationView(S, uid) {
  const a = await S.att(uid);
  if (!a) return emptyState({ title: "No attestation with this UID", text: uid, action: { label: "All attestations", href: "#/attestations" } });
  const s = await S.schema(a.schema).catch(() => null);
  const st = S.state(a);
  const me = S.me();
  let decoded = null, bad = null;
  if (s && s.fields) { try { decoded = L.decodeData(s.fields, a.data); } catch (e) { bad = `The data does not decode with the schema's fields (${e.shortMessage || e.message}).`; } }
  const head = h("div", { class: "eas-head" },
    h("div", null, h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/attestations" }, "Attestations"), " / ", short(uid)),
      h("h2", null, "Attestation ", statePill(st))));
  const info = tiles([
    ["UID", uidFull(a.uid, "attestation UID")],
    ["Schema", h("span", null, schemaCell(S, a.schema), " ", h("span", { class: "mono faint sm" }, short(a.schema)))],
    ["Attester", who(S, a.attester)],
    ["Recipient", who(S, a.recipient)],
    ["Created", h("span", null, dateText(a.time), h("span", { class: "faint sm" }, ` (${ago(S, a.time)})`))],
    ["Expiration", a.expirationTime === 0n ? "never" : dateText(a.expirationTime)],
    ["Revoked", a.revocationTime > 0n ? dateText(a.revocationTime) : "no"],
    ["Revocable", a.revocable ? "yes" : "no"],
    ["Referenced attestation", a.refUID === ZeroHash ? "none" : uidLink(a.refUID)],
  ], { cols: 3 });
  const data = panel("Data", decoded
    ? table(["Field", "Type", "Value"], decoded.map((d) => h("tr", null, h("td", null, h("b", null, d.name)), h("td", { class: "mono" }, d.type),
      h("td", { class: "mono eas-val" }, d.type === "address" ? who(S, d.value) : L.valueText(d.type, d.value)))), "No fields.")
    : h("p", { class: bad ? "note err" : "muted sm" }, bad || "The schema could not be read."),
  h("details", { class: "eas-raw" }, h("summary", null, "Raw data"), h("p", { class: "mono sm eas-hex" }, a.data)));
  // Revoke: the attester, while revocable and not revoked.
  let rv = null;
  if (a.revocable && a.revocationTime === 0n) {
    const b = h("button", { type: "button", class: "btn eas-revoke" }, "Revoke");
    const acts = h("div", { class: "eas-acts" }, b);
    disabledWhy(b, !me ? "Connect a wallet first." : !same(me, a.attester) ? `Only the attester (${short(a.attester)}) can revoke it.` : null);
    b.addEventListener("click", async () => {
      if (!(await confirmDialog({ title: "Revoke this attestation?", body: h("p", null, "It stays on-chain with its revocation time; readers then treat it as no longer valid. This cannot be undone."), confirm: "Revoke" }))) return;
      b.disabled = true;
      try {
        await S.send(S.txs, `revoke attestation ${short(uid)}`, [await callOf(S.eas, "revoke", [{ schema: a.schema, data: { uid: a.uid, value: 0n } }], `EAS.revoke(${S.schemaTitle(a.schema)}, ${short(uid)})`)],
          { done: "Revoked." });
      } finally { b.disabled = false; }
    });
    rv = panel("Revoke", h("p", { class: "muted sm" }, "The attester can revoke this attestation. ", help("revocable")), acts);
  }
  return h("div", null, head, info, data, rv, rv ? txPanel(S) : null);
}

// ---------------------------------------------------------------- an address

async function addressView(S, addr) {
  const made = S.attestations.filter((a) => same(a.attester, addr));
  const got = S.attestations.filter((a) => same(a.recipient, addr));
  const regs = S.schemas.filter((s) => same(s.registerer, addr));
  const me = S.me();
  const head = h("div", { class: "eas-head" }, h("div", null, h("h2", null, me && same(me, addr) ? "Your attestations" : "Address"),
    h("p", { class: "eas-uid" }, h("span", { class: "mono" }, addr), copyBtn(addr, "address"))));
  const t = tiles([["Attestations made", group(made.length)], ["Attestations received", group(got.length)], ["Schemas registered", group(regs.length)]], { cols: 3 });
  return h("div", null, head, t,
    panel("Attestations made", await attTable(S, made, h("p", { class: "muted sm" }, "None."))),
    panel("Attestations received", await attTable(S, got, h("p", { class: "muted sm" }, "None."))),
    regs.length ? panel("Schemas registered", table(["UID", "Fields", "Revocable", "Attestations"], await schemaRows(S, [...regs].reverse()))) : null);
}

// ---------------------------------------------------------------- timestamp

async function timestampView(S) {
  const me = S.me();
  const dataF = h("textarea", { id: "eas-ts", rows: "4", placeholder: "Text, or a 0x hash of 64 hex digits (for example the SHA-256 or keccak256 of a file)", spellcheck: "false" });
  const wrap = h("div", { class: "fld" }, h("label", { for: "eas-ts" }, h("span", { class: "pn" }, "Data"), h("span", { class: "ty" }, "text is hashed with keccak256; a 32-byte hex value is used as is")), dataF);
  const out = S.txs;
  const frm = form({
    fields: [{ wrap }], noWallet: () => !me,
    render: async () => {
      const L1 = "Timestamp";
      if (!dataF.value.trim()) return { label: L1, block: "Enter the data to timestamp." };
      const k = L.timestampKey(dataF.value);
      const t = await S.eas.getTimestamp(k.key);
      return {
        label: L1, block: t > 0n ? `Already timestamped at ${dateText(t)}: each value can be timestamped once.` : null,
        preview: preview([["Value", h("span", { class: "mono" }, k.key)], ["From", k.hashed ? "keccak256 of the text" : "the hex value as entered"], ["Timestamp", t > 0n ? dateText(t) : "none yet"]]),
      };
    },
    submit: async () => {
      const k = L.timestampKey(dataF.value);
      await S.send(out, "timestamp data", [await callOf(S.eas, "timestamp", [k.key], `EAS.timestamp(${short(k.key)})`)], { done: `Timestamped ${short(k.key)}.` });
    },
  });
  const rows = S.timestamps.slice(0, PAGE).map((t) => h("tr", null, h("td", { class: "mono" }, h("span", { title: t.data }, short(t.data)), copyBtn(t.data, "value")),
    h("td", null, dateText(t.time)), h("td", null, ago(S, t.time))));
  return h("div", null, h("div", { class: "eas-head" }, h("h2", null, "Timestamp data")),
    h("div", { class: "eas-grid" }, panel("Timestamp", h("p", { class: "muted sm" }, "Record on-chain that a value existed at this block's time, without publishing the data itself. ", help("eas-timestamp")), frm),
      txPanel(S)),
    panel("Recent timestamps", table(["Data", "Time", "Age"], rows, h("p", { class: "muted sm" }, "No timestamps yet."))));
}
