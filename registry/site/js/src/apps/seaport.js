// Seaport 1.6 NFT marketplace app: listings and offers that sellers and
// bidders validate on-chain, indexed from Seaport's OrderValidated,
// OrderFulfilled, OrderCancelled and CounterIncremented logs and checked
// with getOrderStatus. Views (hash routes): #/ explore (collections and
// listings), #/item/<collection>/<id> (buy, list, offer, accept, cancel),
// #/activity, #/account (items held, your listings and offers).
//
// Each action is one wallet transaction (wallet_sendCalls):
// - list: setApprovalForAll(Seaport) when missing, Seaport.validate([order])
// - buy: tUSD approve when short, fulfillBasicOrder (fulfillOrder when the
//   basic path does not apply or its simulation reverts)
// - offer: tUSD approve when short, Seaport.validate([order])
// - accept an offer: setApprovalForAll(Seaport) when missing, fulfillOrder
// - cancel: Seaport.cancel([components]); cancel all: incrementCounter()
// Conduit key 0 everywhere: approvals go to Seaport itself.

import { Contract, Interface, getAddress } from "ethers";
import {
  h, ethersOf, account, emptyState, connectButton, dataTable, skeleton, fmt, tiles, panel, input, select, runBatch, callOf, approveCalls, errText, tokenInfo, addrView, short, group, duration, parseAmount, copyBtn,
  friendlyError, toast, receivesNative, forgetReceiver, enableReceivingCall, runStarknet, disabledWhy, help, confirmDialog,
} from "./common.js";
import { relTime } from "../ui.js";
import { faucetPanel } from "./faucet.js";
import * as O from "./seaport-orders.js";
import * as N from "./seaport-nft.js";

const DURATIONS = [["86400", "1 day"], ["259200", "3 days"], ["604800", "7 days"], ["2592000", "1 month (30 days)"], ["7776000", "3 months (90 days)"], ["15552000", "6 months (180 days)"]];
const lc = (a) => String(a || "").toLowerCase();
const same = (a, b) => lc(a) === lc(b);

export async function mount(box, env) {
  const S = new Market(env);
  env.seaportCollections = S.cols;
  const stats = h("div", { class: "sp-stats" });
  const nav = h("nav", { class: "xtabs sp-nav", "aria-label": "Marketplace", role: "tablist" });
  const view = h("div", { class: "sp-view" });
  const status = h("p", { class: "faint sm sp-status" });
  box.replaceChildren(stats, status, nav, view);

  let seq = 0;
  const route = async () => {
    const my = ++seq;
    if (S.onBusy) S.onBusy(true);
    const r = parseRoute(location.hash);
    nav.replaceChildren(...[["#/", "Explore", r.view === "explore" || r.view === "item"], ["#/activity", "Activity", r.view === "activity"], ["#/account", "Account", r.view === "account"]]
      .map(([href, t, on]) => h("a", { href, role: "tab", "aria-selected": on ? "true" : "false" }, t)));
    renderStats(S, stats);
    let el;
    try {
      if (r.view === "item") el = await itemView(S, r.collection, r.id, () => route());
      else if (r.view === "activity") el = await activityView(S);
      else if (r.view === "account") el = await accountView(S, () => route());
      else el = await exploreView(S, r.collection);
    } catch (e) {
      el = h("p", { class: "note err" }, errText(e, S.iface));
    }
    if (my === seq) view.replaceChildren(el);
    S.onBusy(false);
  };
  S.onChange = route;
  // aria-busy while the order book or a view is being read (tests wait on it too).
  let busy = 0;
  S.onBusy = (on) => { busy += on ? 1 : -1; box.setAttribute("aria-busy", busy > 0 ? "true" : "false"); };
  window.addEventListener("hashchange", () => { route(); window.scrollTo({ top: box.offsetTop - 80 }); });
  env.onAccount(() => route());

  view.replaceChildren(skeleton("cards", 8));
  status.textContent = "Reading Seaport's order logs…";
  await S.load(status);
  await route();
}

function parseRoute(hash) {
  const p = (hash || "").replace(/^#\/?/, "").split("/").filter(Boolean);
  if (p[0] === "item" && p[1] && p[2]) return { view: "item", collection: p[1], id: p[2] };
  if (p[0] === "activity") return { view: "activity" };
  if (p[0] === "account") return { view: "account" };
  if (p[0] === "collection" && p[1]) return { view: "explore", collection: p[1] };
  return { view: "explore" };
}

// ---------------------------------------------------------------- the order book

class Market {
  constructor(env) {
    this.env = env;
    const c = env.cfg.contract;
    this.addr = getAddress(c.evm);
    this.from = c.deploy_block || 0;
    this.seaport = new Contract(this.addr, O.SEAPORT_ABI, ethersOf(env));
    this.iface = new Interface(O.SEAPORT_ABI);
    this.cols = N.configCollections(env.cfg);
    this.tusd = env.cfg.tusd && env.cfg.tusd.evm ? getAddress(env.cfg.tusd.evm) : null;
    // Native STRK payouts: Seaport pays the seller's 160-bit address, which
    // reaches the seller's account only if they registered it (HdRegistry
    // register_account, "Enable receiving from contracts"). recv: seller ->
    // true | false | null (cannot tell), filled by loadReceivers.
    // cfg.nativePayouts skips the check (a network where every address resolves).
    this.forceNative = !!env.cfg.nativePayouts;
    this.recv = new Map();
    this.valueSymbol = env.cfg.valueSymbol || "STRK";
    this.orders = new Map();
    this.activity = [];
    this.money = new Map();
    this.blockTimes = new Map();
    this.now = BigInt(Math.floor(Date.now() / 1000));
    this.head = null;
    this.error = null;
    // One transaction list for the page: it outlives the views re-rendered after each transaction.
    this.txs = h("div", { class: "txlist" });
  }

  me() {
    const a = account(this.env);
    return a ? getAddress(a) : null;
  }

  /// Read the order book: Seaport's logs, then each order's status. The
  /// views keep the previous book until the new one is complete.
  async load(status) {
    const p = ethersOf(this.env);
    this.status = status || this.status;
    if (this.onBusy) this.onBusy(true);
    try {
      // eth_getLogs straight from the provider: ethers answers an identical
      // request from the last 250 ms, which would hide a fill just sent.
      const [raw, block] = await Promise.all([
        this.env.shim.request({ method: "eth_getLogs", params: [{ address: this.addr, fromBlock: "0x" + this.from.toString(16), toBlock: "latest" }] }),
        p.getBlock("latest"),
      ]);
      const logs = raw.map((l) => ({ topics: l.topics, data: l.data, blockNumber: Number(l.blockNumber), index: Number(l.logIndex), transactionHash: l.transactionHash }));
      if (block) this.now = BigInt(block.timestamp);
      const book = { orders: new Map(), activity: [] };
      this.ingest(logs, book);
      await this.check(book);
      this.orders = book.orders;
      this.activity = book.activity;
      this.head = block ? block.number : null;
      this.error = null;
      const upTo = this.head === null ? "the latest block" : `block ${group(this.head)}`;
      if (status) status.replaceChildren(logs.length ? `Order book read from ${group(logs.length)} Seaport event${logs.length === 1 ? "" : "s"}, up to ${upTo}. ` : `No Seaport orders yet (read up to ${upTo}). `,
        h("button", { type: "button", class: "lnk", onclick: () => this.refresh() }, "Refresh"));
    } catch (e) {
      this.error = errText(e, this.iface);
      if (status) status.replaceChildren(h("span", { class: "vbad" }, `Could not read Seaport's logs: ${this.error}. `),
        h("button", { type: "button", class: "lnk", onclick: () => this.refresh() }, "Retry"));
    } finally {
      if (this.onBusy) this.onBusy(false);
    }
  }

  /// Re-read the order book (one read at a time), then redraw the view.
  refresh() {
    this.queue = (this.queue || Promise.resolve()).then(async () => {
      if (this.status) this.status.prepend(h("span", { class: "faint" }, "Updating… "));
      await this.load(this.status);
      if (this.onChange) await this.onChange();
    });
    return this.queue;
  }

  /// Orders and activity from Seaport's logs, in log order.
  ingest(logs, book) {
    const sorted = [...logs].sort((a, b) => a.blockNumber - b.blockNumber || a.index - b.index);
    const moved = new Map(); // offerer -> [block of each CounterIncremented]
    for (const l of sorted) {
      let ev;
      try {
        ev = this.iface.parseLog(l);
      } catch (e) { continue; }
      if (!ev) continue;
      const at = { block: l.blockNumber, index: l.index, tx: l.transactionHash };
      if (ev.name === "OrderValidated") {
        const params = O.plainParams(ev.args.orderParameters);
        const cls = O.classify(params);
        if (!book.orders.has(ev.args.orderHash)) {
          book.orders.set(ev.args.orderHash, { hash: ev.args.orderHash, params, cls, ...at, cancelled: false, fills: 0, state: null, issue: null });
          book.activity.push({ type: cls.kind === "offer" ? "offer" : cls.kind === "listing" ? "list" : "order", order: ev.args.orderHash, nft: cls.nft, currency: cls.currency,
            price: cls.price(params.startTime), from: params.offerer, to: null, ...at });
        }
      } else if (ev.name === "OrderFulfilled") {
        const s = O.saleOf(ev.args);
        const o = book.orders.get(ev.args.orderHash);
        if (o) o.fills++;
        book.activity.push({ type: "sale", order: ev.args.orderHash, nft: s.nft, currency: s.currency, price: s.price, from: s.seller, to: s.buyer, accepted: s.accepted, ...at });
      } else if (ev.name === "OrderCancelled") {
        const o = book.orders.get(ev.args.orderHash);
        if (o) o.cancelled = true;
        book.activity.push({ type: "cancel", order: ev.args.orderHash, nft: o ? o.cls.nft : null, currency: o ? o.cls.currency : null, price: o ? o.cls.price(o.params.startTime) : null,
          from: ev.args.offerer, to: null, ...at });
      } else if (ev.name === "CounterIncremented") {
        if (!moved.has(lc(ev.args.offerer))) moved.set(lc(ev.args.offerer), []);
        moved.get(lc(ev.args.offerer)).push(at);
        book.activity.push({ type: "cancel-all", from: ev.args.offerer, nft: null, ...at });
      }
    }
    // An order validated before its offerer's counter moved has a hash that
    // no longer matches: it cannot be filled.
    for (const o of book.orders.values()) {
      o.counterMoved = (moved.get(lc(o.params.offerer)) || []).some((m) => m.block > o.block || (m.block === o.block && m.index > o.index));
    }
    book.activity.reverse();
  }

  /// getOrderStatus of every order that may be open, then whether it can be
  /// filled now: the seller still holds the item and has approved Seaport;
  /// the bidder holds and has allowed the offered tUSD.
  async check(book) {
    const env = this.env;
    const tokens = new Set();
    for (const o of book.orders.values()) if (o.cls.currency && o.cls.currency.itemType === O.ITEM.ERC20) tokens.add(lc(o.cls.currency.token));
    for (const a of book.activity) if (a.currency && a.currency.itemType === O.ITEM.ERC20) tokens.add(lc(a.currency.token));
    if (this.tusd) tokens.add(lc(this.tusd));
    await Promise.all([...tokens].map(async (t) => {
      try { this.money.set(t, await tokenInfo(env, t)); } catch (e) { this.money.set(t, { symbol: short(t), decimals: 18 }); }
    }));
    const open = [...book.orders.values()].filter((o) => o.cls.kind !== "other");
    await Promise.all(open.map(async (o) => {
      let st = null;
      try {
        const r = await this.seaport.getOrderStatus(o.hash);
        st = { isValidated: r[0], isCancelled: r[1], totalFilled: r[2], totalSize: r[3] };
      } catch (e) {
        st = o.cancelled ? { isValidated: true, isCancelled: true, totalFilled: 0n, totalSize: 0n } : null;
      }
      o.status = st;
      o.state = O.orderState({ params: o.params, status: st, now: this.now, counterMoved: o.counterMoved });
      if (!st && o.fills > 0 && (o.params.orderType === O.ORDER.FULL_OPEN || o.params.orderType === O.ORDER.FULL_RESTRICTED)) o.state = "filled";
      o.issue = null;
      if (o.state !== "active") return;
      try {
        o.issue = await this.issueOf(o);
      } catch (e) { /* unknown: shown as active */ }
    }));
  }

  async issueOf(o) {
    const { cls, params } = o;
    if (cls.kind === "listing") {
      const col = await N.collectionOf(this.env, cls.nft.token);
      const [held, approved] = await Promise.all([N.heldBy(this.env, col, cls.nft.id, params.offerer), N.contractOf(this.env, col).isApprovedForAll(params.offerer, this.addr)]);
      if (held < cls.nft.amount) return "the seller no longer holds the item";
      if (!approved) return "the seller revoked Seaport's approval";
      return null;
    }
    const tok = await tokenInfo(this.env, cls.currency.token);
    const need = cls.price(this.now);
    const [bal, allowed] = await Promise.all([tok.contract.balanceOf(params.offerer), tok.contract.allowance(params.offerer, this.addr)]);
    if (bal < need) return `the bidder holds ${fmt(bal, tok.decimals)} ${tok.symbol}, less than the offer`;
    if (allowed < need) return `the bidder's ${tok.symbol} allowance to Seaport is below the offer`;
    return null;
  }

  /// Latest block time, read fresh (orders start a minute before it).
  async chainNow() {
    try {
      const b = await ethersOf(this.env).getBlock("latest");
      if (b) this.now = BigInt(b.timestamp);
    } catch (e) { /* keep the last one */ }
    return this.now;
  }

  async blockTime(n) {
    if (!this.blockTimes.has(n)) {
      const p = ethersOf(this.env).getBlock(n).then((b) => (b ? b.timestamp : null)).catch(() => null);
      this.blockTimes.set(n, p);
    }
    return this.blockTimes.get(n);
  }

  /// Orders that can be filled now, of `kind`, optionally for one item.
  live(kind, col, id) {
    return [...this.orders.values()].filter((o) => o.cls.kind === kind && o.state === "active" && !o.issue
      && (!col || (same(o.cls.nft.token, col) && (id === undefined || o.cls.nft.id === BigInt(id)))));
  }

  mine(kind) {
    const me = this.me();
    if (!me) return [];
    return [...this.orders.values()].filter((o) => o.cls.kind === kind && same(o.params.offerer, me)).sort((a, b) => b.block - a.block);
  }

  /// "12.5 tUSD", from a currency { itemType, token }.
  price(currency, v) {
    if (!currency) return "-";
    if (currency.itemType === O.ITEM.NATIVE) return `${fmt(v, 18, 4)} ${this.valueSymbol}`;
    const t = this.money.get(lc(currency.token)) || { symbol: short(currency.token), decimals: 18 };
    return `${fmt(v, t.decimals, 4)} ${t.symbol}`;
  }

  currencyName(currency) {
    if (!currency) return "-";
    if (currency.itemType === O.ITEM.NATIVE) return this.valueSymbol;
    return (this.money.get(lc(currency.token)) || { symbol: short(currency.token) }).symbol;
  }

  /// Look up whether the sellers of native STRK listings can receive STRK.
  async loadReceivers(list) {
    if (this.forceNative) return;
    await Promise.all(list.filter((o) => o.cls.currency.itemType === O.ITEM.NATIVE).map(async (o) => {
      const k = lc(o.params.offerer);
      if (!this.recv.has(k)) this.recv.set(k, await receivesNative(this.env, o.params.offerer));
    }));
  }

  /// Can a buyer fill this listing here? null, or the reason it cannot.
  blocked(o) {
    if (o.cls.currency.itemType !== O.ITEM.NATIVE || this.forceNative) return null;
    const r = this.recv.get(lc(o.params.offerer));
    if (r === true) return null;
    return r === false ? NATIVE_NOTE : NATIVE_UNKNOWN;
  }
}

const NATIVE_NOTE = "The seller has not turned on \"Enable receiving from contracts\", so Seaport cannot pay them native STRK and buying would fail. Buying this listing is off until they do; listings in tUSD work.";
const NATIVE_UNKNOWN = "This network's registry cannot tell whether the seller can receive native STRK, so buying this STRK listing is off. Listings in tUSD work.";

// ---------------------------------------------------------------- shared bits

function renderStats(S, el) {
  const listings = S.live("listing");
  const offers = S.live("offer");
  const sales = S.activity.filter((a) => a.type === "sale");
  const byCur = (list, f) => {
    const m = new Map();
    for (const x of list) {
      const c = f(x);
      if (!c.currency) continue;
      const k = `${c.currency.itemType}:${lc(c.currency.token)}`;
      m.set(k, { currency: c.currency, values: [...((m.get(k) || {}).values || []), c.v] });
    }
    return [...m.values()];
  };
  const floor = byCur(listings, (o) => ({ currency: o.cls.currency, v: o.cls.price(S.now) })).map((g) => S.price(g.currency, g.values.reduce((a, b) => (b < a ? b : a))));
  const volume = byCur(sales, (a) => ({ currency: a.currency, v: a.price })).map((g) => S.price(g.currency, g.values.reduce((a, b) => a + b, 0n)));
  const best = byCur(offers, (o) => ({ currency: o.cls.currency, v: o.cls.price(S.now) })).map((g) => S.price(g.currency, g.values.reduce((a, b) => (b > a ? b : a))));
  // Counters at 0 stay hidden.
  const t = [
    listings.length ? ["Listed", group(listings.length)] : null,
    floor.length ? ["Floor price", floor.join(", ")] : null,
    offers.length ? ["Open offers", group(offers.length)] : null,
    best.length ? ["Best offer", best.join(", ")] : null,
    sales.length ? ["Sales", group(sales.length)] : null,
    volume.length ? ["Volume", volume.join(", ")] : null,
  ].filter(Boolean);
  el.replaceChildren(...(t.length ? [tiles(t)] : []));
}

/// The transaction list, hidden until it has a transaction.
function txPanel(out) {
  const p = panel("Transactions", out);
  p.classList.add("app-txs");
  return p;
}

function art(col, id, info, cls = "sp-art") {
  return h("div", { class: cls, html: N.cardSvg(col, id, info) });
}

const itemHref = (token, id) => `#/item/${getAddress(token)}/${BigInt(id)}`;

/// A table row's item cell: thumbnail, title and collection, linked to the item page.
async function itemCell(S, nft) {
  if (!nft) return h("span", { class: "faint" }, "-");
  let col, info;
  try {
    col = await N.collectionOf(S.env, nft.token);
    info = await N.itemOf(S.env, col, nft.id);
  } catch (e) {
    return h("span", { class: "mono sm" }, `${short(nft.token)} #${N.shortId(nft.id)}`);
  }
  return h("div", { class: "sp-it" }, art(col, nft.id, info, "sp-thumb"),
    h("div", { class: "sp-itx" }, h("a", { href: itemHref(nft.token, nft.id) }, info.title), h("div", { class: "faint sm" }, col.name, nft.amount > 1n ? ` · ${group(nft.amount)} units` : "")));
}

function who(S, a) {
  if (!a) return h("span", { class: "faint" }, "-");
  const me = S.me();
  if (me && same(a, me)) return h("b", null, "you");
  return addrView(S.env, a);
}

function ends(S, endTime) {
  const left = BigInt(endTime) - S.now;
  return left > 0n ? `in ${duration(left)}` : "ended";
}

function tag(type) {
  const t = { sale: ["Sale", "sale"], list: ["Listing", "list"], offer: ["Offer", "offer"], cancel: ["Cancel", "cancel"], "cancel-all": ["Cancel all", "cancel"], order: ["Order", ""] }[type] || [type, ""];
  return h("span", { class: `sp-tag ${t[1]}` }, t[0]);
}

function txLink(S, hash) {
  const ex = S.env.net.explorer;
  return ex ? h("a", { href: `${ex}/tx/${hash}`, target: "_blank", rel: "noopener", class: "mono sm" }, short(hash)) : h("span", { class: "mono sm" }, short(hash));
}

// Column roles for the shared table (ds.js dataTable): the item or
// collection is the card title on phones, the event tag sits beside it,
// actions get a full-width row, the transaction hash is left out.
const COLS = {
  Collection: { label: "Collection", role: "pri" }, Item: { label: "Item", role: "pri" }, Event: { label: "Event", role: "tag" },
  Price: { label: "Price", num: true }, Floor: { label: "Floor", num: true }, "Best offer": { label: "Best offer", num: true },
  Volume: { label: "Volume", num: true }, Sales: { label: "Sales", num: true }, Listed: { label: "Listed", num: true },
  Quantity: { label: "Quantity", num: true }, Transaction: { label: "Transaction", role: "lo" }, To: { label: "To", role: "lo" },
  Standard: { label: "Standard", role: "lo" }, "": { label: "", role: "act" },
};

// On an item page the price is the title of each card.
const PRICE_PRI = { label: "Price", num: true, role: "pri" };

/// A table; on narrow screens each row is a card (ds.js dataTable).
function table(head, rows, empty) {
  if (!rows.length) return empty instanceof Node ? empty : h("div", { class: "empty sp-empty" }, empty);
  return dataTable(head.map((t) => COLS[t] || t), rows, { tableCls: "sp-t" });
}

/// Run one action as one wallet transaction, then re-read the order book.
async function send(S, out, label, calls, opts = {}) {
  const rc = await runBatch(S.env, out, label, calls, S.iface, opts);
  if (rc) await S.refresh();
  return rc;
}

/// A button that runs `fn`; errors before anything is sent show in `out`.
function btn(text, out, fn, cls = "btn primary") {
  const b = h("button", { type: "button", class: cls }, text);
  b.addEventListener("click", async () => {
    b.disabled = true;
    try {
      await fn();
    } catch (e) {
      const f = friendlyError(e, S_IFACE);
      out.prepend(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Not sent"), h("span", null, f.text, f.fix ? [" ", f.fix] : null)));
      toast(`${text}: not sent. ${f.text}`, { kind: "bad", extra: f.fix ? f.fix.cloneNode(true) : null });
    } finally {
      b.disabled = false;
    }
  });
  return b;
}
const S_IFACE = new Interface(O.SEAPORT_ABI);

/// Does the batch go through in simulation (starknet_estimateFee)? Only a
/// revert (error 3) says no; anything else (no wallet, RPC error) says yes
/// and leaves the answer to the wallet transaction itself.
async function simulates(env, calls) {
  if (!env.shim.signer || !env.shim.callsOf || !env.shim.estimateCalls) return true;
  try {
    const sn = [];
    for (const c of calls) sn.push(...(await env.shim.callsOf({ to: c.to, data: c.data, value: c.value ? "0x" + BigInt(c.value).toString(16) : undefined })));
    await env.shim.estimateCalls(sn);
    return true;
  } catch (e) {
    return !(e && e.code === 3);
  }
}

// ---------------------------------------------------------------- explore

async function exploreView(S, colFilter) {
  const root = h("div");
  if (S.error && !S.orders.size) {
    root.append(h("p", { class: "note err" }, `The order book could not be read: ${S.error}`));
  }
  // Collections: the configured ones and any that appear in orders.
  const addrs = new Map(S.cols.map((c) => [lc(c.evm), c]));
  for (const o of S.orders.values()) if (o.cls.nft && !addrs.has(lc(o.cls.nft.token))) addrs.set(lc(o.cls.nft.token), null);
  const cols = (await Promise.all([...addrs].map(async ([a, c]) => c || N.collectionOf(S.env, a).catch(() => null)))).filter(Boolean);
  const sales = S.activity.filter((a) => a.type === "sale");
  const rows = cols.map((c) => {
    const ls = S.live("listing", c.evm), os = S.live("offer", c.evm), ss = sales.filter((a) => a.nft && same(a.nft.token, c.evm));
    const floor = cheapest(S, ls);
    const best = highest(S, os);
    const vol = sumBy(S, ss);
    return h("tr", { class: colFilter && same(colFilter, c.evm) ? "sel" : null },
      h("td", null, h("a", { href: `#/collection/${c.evm}` }, c.name), h("div", { class: "faint sm" }, addrView(S.env, c.evm, "collection address"))),
      h("td", null, h("span", { class: "kind" }, c.standard.toUpperCase())),
      h("td", { class: "num" }, ls.length ? group(ls.length) : "-"),
      h("td", { class: "num" }, floor ? S.price(floor.cls.currency, floor.cls.price(S.now)) : "-"),
      h("td", { class: "num" }, best ? S.price(best.cls.currency, best.cls.price(S.now)) : "-"),
      h("td", { class: "num" }, vol || "-"),
      h("td", { class: "num" }, ss.length ? group(ss.length) : "-"));
  });
  const colPanel = panel("Collections", table(["Collection", "Standard", "Listed", "Floor", "Best offer", "Volume", "Sales"], rows,
    "No NFT collections are deployed with this marketplace yet."));

  // Listings grid with filters.
  const colSel = select("Collection", [["", "All collections"], ...cols.map((c) => [c.evm, c.name])]);
  const sortSel = select("Sort by", [["price-asc", "Price: low to high"], ["price-desc", "Price: high to low"], ["recent", "Recently listed"], ["ending", "Ending soon"]]);
  if (colFilter) colSel.el.value = getAddress(colFilter);
  const grid = h("div");
  const draw = async () => {
    let ls = S.live("listing", colSel.el.value || null);
    const p = (o) => o.cls.price(S.now);
    const sorts = {
      "price-asc": (a, b) => cmpPrice(a, b, p), "price-desc": (a, b) => cmpPrice(b, a, p),
      recent: (a, b) => b.block - a.block, ending: (a, b) => (a.params.endTime < b.params.endTime ? -1 : 1),
    };
    ls = ls.sort(sorts[sortSel.el.value]);
    if (!ls.length) {
      const me = S.me();
      const anyOffer = S.live("offer").length;
      grid.replaceChildren(emptyState({ icon: "tag", title: colSel.el.value ? "Nothing listed in this collection" : "Nothing listed yet",
        text: "Listing an ENS name or a Uniswap v4 position costs one transaction. Buyers pay in tUSD; the item moves in the same transaction.",
        action: [me ? { label: "List an item", href: "#/account" } : connectButton("Connect wallet to list"),
          anyOffer ? { label: "See open offers", href: "#/activity" } : colSel.el.value ? { label: "All collections", href: "#/" } : null] }));
      return;
    }
    const cards = await Promise.all(ls.map((o) => card(S, o)));
    grid.replaceChildren(h("div", { class: "sp-grid" }, cards));
  };
  colSel.el.addEventListener("change", () => { location.hash = colSel.el.value ? `#/collection/${colSel.el.value}` : "#/"; });
  sortSel.el.addEventListener("change", draw);
  await draw();
  const count = S.live("listing", colSel.el.value || null).length;
  root.append(h("section", { class: "apanel" }, h("div", { class: "sp-bar" }, h("h2", null, "Listings", count ? h("span", { class: "faint sm" }, ` ${group(count)}`) : null),
    S.live("listing").length ? h("div", { class: "sp-filters" }, colSel.wrap, sortSel.wrap) : null), grid), colPanel);

  // Open any item by collection and token id.
  root.append(openForm(S));
  if (S.txs.children.length) root.append(panel("Transactions", S.txs));
  return root;
}

const cmpPrice = (a, b, p) => {
  // Group by currency, then by amount.
  // ERC20 prices first, then native.
  const key = (o) => `${o.cls.currency.itemType === O.ITEM.NATIVE ? 9 : o.cls.currency.itemType}:${lc(o.cls.currency.token)}`;
  const ka = key(a), kb = key(b);
  if (ka !== kb) return ka < kb ? -1 : 1;
  const x = p(a), y = p(b);
  return x < y ? -1 : x > y ? 1 : 0;
};

function cheapest(S, list) {
  return list.slice().sort((a, b) => cmpPrice(a, b, (o) => o.cls.price(S.now)))[0] || null;
}
function highest(S, list) {
  return list.slice().sort((a, b) => cmpPrice(b, a, (o) => o.cls.price(S.now)))[0] || null;
}
function sumBy(S, acts) {
  const m = new Map();
  for (const a of acts) {
    if (!a.currency) continue;
    const k = `${a.currency.itemType}:${lc(a.currency.token)}`;
    m.set(k, { c: a.currency, v: ((m.get(k) || {}).v || 0n) + a.price });
  }
  return [...m.values()].map((x) => S.price(x.c, x.v)).join(", ");
}

async function card(S, o) {
  const nft = o.cls.nft;
  let col, info;
  try {
    col = await N.collectionOf(S.env, nft.token);
    info = await N.itemOf(S.env, col, nft.id);
  } catch (e) {
    col = { evm: nft.token, name: short(nft.token), standard: nft.itemType === O.ITEM.ERC1155 ? "erc1155" : "erc721" };
    info = { title: `#${N.shortId(nft.id)}` };
  }
  return h("a", { class: "sp-card", href: itemHref(nft.token, nft.id) }, art(col, nft.id, info),
    h("div", { class: "sp-cb" }, h("span", { class: "t", title: info.title }, info.title), h("span", { class: "c" }, col.name, nft.amount > 1n ? ` · ${group(nft.amount)} units` : ""),
      h("span", { class: "p" }, S.price(o.cls.currency, o.cls.price(S.now))), h("span", { class: "e" }, `Ends ${ends(S, o.params.endTime)}`)));
}

function openForm(S) {
  const colIn = input({ label: "Collection", hint: "ERC721 or ERC1155 address", placeholder: "0x...", mono: true });
  const idIn = input({ label: "Token id", hint: "uint256", placeholder: "1", inputmode: "numeric" });
  const out = h("div", { class: "out" });
  const go = btn("Open item", out, async () => {
    const a = colIn.value.trim();
    if (!/^0x[0-9a-fA-F]{40}$/.test(a)) throw new Error("collection: an EVM address, 0x and 40 hex digits");
    let id;
    try { id = BigInt(idIn.value.trim()); } catch (e) { throw new Error("token id: a whole number"); }
    await N.collectionOf(S.env, a);
    location.hash = itemHref(a, id);
  }, "btn sm");
  return panel("Open an item", h("p", { class: "faint sm" }, "Any ERC721 or ERC1155 contract deployed through hyperdrive on this network. Collections outside the list above are not scanned for holders; open their items by token id."),
    h("div", { class: "fform arow" }, colIn.wrap, idIn.wrap, h("div", { class: "factions" }, go)), out);
}

// ---------------------------------------------------------------- item

async function itemView(S, colAddr, idText, rerender) {
  const env = S.env;
  if (!/^0x[0-9a-fA-F]{40}$/.test(colAddr)) throw new Error("not a collection address");
  const id = BigInt(idText);
  const col = await N.collectionOf(env, colAddr);
  const nftC = N.contractOf(env, col);
  const [info, owner] = await Promise.all([N.itemOf(env, col, id), N.ownerOf(env, col, id)]);
  const me = S.me();
  const held = me ? await N.heldBy(env, col, id, me) : 0n;
  const listings = S.live("listing", col.evm, id).sort((a, b) => cmpPrice(a, b, (o) => o.cls.price(S.now)));
  const offers = S.live("offer", col.evm, id).sort((a, b) => cmpPrice(b, a, (o) => o.cls.price(S.now)));
  await S.loadReceivers(listings);
  const myListings = me ? listings.filter((o) => same(o.params.offerer, me)) : [];
  const out = S.txs;
  const tusd = S.tusd ? await tokenInfo(env, S.tusd).catch(() => null) : null;
  const tusdBal = me && tusd ? await tusd.contract.balanceOf(me).catch(() => null) : null;

  // Price box: the cheapest listing, buy or cancel; else "not listed".
  const box = h("div", { class: "sp-box" });
  const best = listings[0];
  if (best) {
    const price = best.cls.price(S.now);
    const mineBest = me && same(best.params.offerer, me);
    const why = S.blocked(best);
    box.append(h("h3", null, `Listed ${best.cls.nft.amount > 1n ? `(${group(best.cls.nft.amount)} units) ` : ""}· ends ${ends(S, best.params.endTime)}`),
      h("div", { class: "sp-price" }, S.price(best.cls.currency, price)),
      h("p", { class: "faint sm" }, "Seller ", who(S, best.params.offerer)));
    const acts = h("div", { class: "sp-acts" });
    if (mineBest) acts.append(btn("Cancel listing", out, () => cancel(S, out, best, info.title), "btn"));
    else if (why) acts.append(h("p", { class: "note err" }, why));
    const short_ = me && !mineBest && !why && best.cls.currency.itemType === O.ITEM.ERC20 && tusd && same(best.cls.currency.token, tusd.address) && tusdBal !== null && tusdBal < price;
    if (mineBest || why) { /* above */ } else if (!me) acts.append(connectButton("Connect wallet to buy"));
    else if (short_) acts.append(h("button", { type: "button", class: "btn primary", disabled: true, title: `Not enough ${tusd.symbol}` }, `Not enough ${tusd.symbol}`));
    else acts.append(btn("Buy now", out, () => buy(S, out, best, info.title)));
    box.append(acts);
    if (short_) {
      box.append(h("p", { class: "note err" }, `You hold ${fmt(tusdBal, tusd.decimals)} ${tusd.symbol}; this costs ${S.price(best.cls.currency, price)}.`));
      const f = faucetPanel(env, out, rerender);
      if (f) box.append(f);
    }
  } else {
    box.append(h("h3", null, "Not listed"), h("p", { class: "faint sm" }, held > 0n ? "You hold this item. List it below." : "No active listing for this item."));
  }

  // Offer form (not for the holder of an ERC721), list form (holder).
  const sideForms = [];
  if (held > 0n) sideForms.push(listForm(S, col, nftC, id, info, held, out));
  if (!(col.standard === "erc721" && held > 0n)) sideForms.push(offerForm(S, col, id, info, out, tusd, tusdBal, rerender));

  // Listings and offers tables.
  const lRows = listings.map((o) => {
    const mine = me && same(o.params.offerer, me);
    const why = S.blocked(o);
    return h("tr", null, h("td", { class: "num" }, S.price(o.cls.currency, o.cls.price(S.now))), h("td", { class: "num" }, group(o.cls.nft.amount)),
      h("td", null, ends(S, o.params.endTime)), h("td", null, who(S, o.params.offerer)),
      h("td", null, mine ? btn("Cancel", out, () => cancel(S, out, o, info.title), "btn sm") : why ? h("span", { class: "faint sm", title: why }, "Off: seller cannot receive STRK")
        : me ? btn("Buy", out, () => buy(S, out, o, info.title), "btn primary sm") : null));
  });
  const oRows = offers.map((o) => {
    const mine = me && same(o.params.offerer, me);
    return h("tr", null, h("td", { class: "num" }, S.price(o.cls.currency, o.cls.price(S.now))), h("td", { class: "num" }, group(o.cls.nft.amount)),
      h("td", null, ends(S, o.params.endTime)), h("td", null, who(S, o.params.offerer)),
      h("td", null, mine ? btn("Cancel", out, () => cancel(S, out, o, info.title), "btn sm")
        : held >= o.cls.nft.amount ? btn("Accept", out, () => accept(S, out, o, col, nftC, info.title), "btn primary sm") : null));
  });
  const acts = S.activity.filter((a) => a.nft && same(a.nft.token, col.evm) && a.nft.id === id);
  const aRows = await activityRows(S, acts, false);

  const details = tiles([
    ...info.facts.map(([k, v]) => [k, v]),
    ...(info.expires ? [["Expires", new Date(Number(info.expires) * 1000).toISOString().slice(0, 10)]] : []),
    col.standard === "erc721" ? ["Owner", owner ? who(S, owner) : "none (burned or not minted)"] : ["You hold", group(held)],
    ["Collection", addrView(env, col.evm, "collection address")],
    ["Standard", col.standard.toUpperCase()],
  ]);
  // Hashes and raw on-chain values, for those who need them.
  const raw = h("details", { class: "sp-raw" }, h("summary", null, "Token id and raw values"),
    h("dl", { class: "sp-rawdl" },
      h("dt", null, "token id"), h("dd", null, h("span", { class: "mono sm" }, id.toString()), " ", copyBtn(id.toString(), "token id")),
      ...(info.raw || []).flatMap(([k, v]) => [h("dt", null, k), h("dd", null, h("span", { class: "mono sm" }, v))])));

  // On narrow screens: image, then title and price, then details (CSS order).
  const left = h("div", { class: "sp-left" }, art(col, id, info), h("div", { class: "sp-details" }, panel("Details", details, raw)));
  const right = h("div", { class: "sp-right" },
    h("a", { href: `#/collection/${col.evm}`, class: "sm" }, col.name),
    h("h2", { class: "sp-title" }, info.title),
    h("p", { class: "faint sm" }, col.standard === "erc721" ? ["Owned by ", owner ? who(S, owner) : "nobody"] : (held > 0n ? `You hold ${group(held)}` : "ERC1155 item")),
    box, ...sideForms,
    txPanel(out));
  return h("div", null,
    h("nav", { class: "crumbs sm" }, h("a", { href: "#/" }, "Explore"), " / ", h("a", { href: `#/collection/${col.evm}` }, col.name), " / ", info.title),
    h("div", { class: "sp-item" }, left, right),
    panel("Listings", table([PRICE_PRI, "Quantity", "Expires", "From", ""], lRows, "No active listings.")),
    panel("Offers", table([PRICE_PRI, "Quantity", "Expires", "From", ""], oRows, "No active offers.")),
    panel("Item activity", table(["Event", PRICE_PRI, "From", "To", "Time", "Transaction"], aRows, "No Seaport activity for this item yet.")));
}

function listForm(S, col, nftC, id, info, held, out) {
  const env = S.env;
  const cur = select("Currency", [...(S.tusd ? [[S.tusd, S.currencyName({ itemType: O.ITEM.ERC20, token: S.tusd })]] : []), ["native", `${S.valueSymbol} (native)`]]);
  // Native STRK: the buyer's payment goes to your 160-bit address, which
  // reaches your account only after "Enable receiving from contracts".
  const nativeBox = h("div", { class: "sp-native", hidden: true });
  let canNative = S.forceNative ? true : null;
  const go = h("span");
  const checkNative = async () => {
    const me = S.me();
    if (cur.el.value !== "native" || S.forceNative || !me) { nativeBox.hidden = true; if (go.btn) disabledWhy(go.btn, null); return; }
    nativeBox.hidden = false;
    nativeBox.replaceChildren(h("p", { class: "faint sm" }, "Checking whether your account can receive native STRK..."));
    canNative = await receivesNative(env, me);
    if (canNative) {
      nativeBox.replaceChildren(h("p", { class: "vok sm" }, "Buyers pay you native STRK directly: your account can receive it (receiving from contracts is on)."));
      if (go.btn) disabledWhy(go.btn, null);
      return;
    }
    const en = h("button", { type: "button", class: "btn sm" }, "Enable receiving from contracts");
    en.addEventListener("click", async () => {
      en.disabled = true;
      const rc = await runStarknet(env, out, "enable receiving from contracts", [enableReceivingCall(env)],
        { done: "Contracts can now pay your account native STRK. You can list in STRK." });
      forgetReceiver(env, me);
      S.recv.delete(lc(me));
      en.disabled = false;
      if (rc) await checkNative();
    });
    nativeBox.replaceChildren(h("p", { class: "note sm" }, canNative === null
      ? "This network's registry cannot confirm that contracts can pay your account native STRK. List in tUSD instead."
      : ["To be paid in STRK, your account must accept native STRK from contracts: Seaport pays you during the buyer's transaction. Turn it on once (one transaction), then list. ", help("native-payout")]),
    canNative === null ? null : en);
    if (go.btn) disabledWhy(go.btn, canNative === null ? "STRK listings need a registry that can confirm your account receives STRK." : "Turn on receiving from contracts first (above), or list in tUSD.");
  };
  const price = input({ label: "Price", placeholder: "0.0", inputmode: "decimal" });
  const qty = input({ label: "Quantity", hint: `you hold ${group(held)}`, value: "1", inputmode: "numeric" });
  const dur = select("Duration", DURATIONS);
  dur.el.value = "2592000";
  const sum = h("dl", { class: "sp-sum" });
  const curOf = () => (cur.el.value === "native" ? { itemType: O.ITEM.NATIVE, token: O.ZERO } : { itemType: O.ITEM.ERC20, token: cur.el.value });
  const decOf = async () => (cur.el.value === "native" ? 18 : (await tokenInfo(env, cur.el.value)).decimals);
  const update = async () => {
    let v = null;
    try { v = parseAmount(price.value, await decOf()); } catch (e) { /* empty */ }
    sum.replaceChildren(h("dt", null, "Listing price"), h("dd", null, v === null ? "-" : S.price(curOf(), v)),
      h("dt", null, "Marketplace fee"), h("dd", null, "none (no fee items in the order)"),
      h("dt", null, "You receive"), h("dd", null, h("b", null, v === null ? "-" : S.price(curOf(), v))));
  };
  price.el.addEventListener("input", update);
  cur.el.addEventListener("change", update);
  cur.el.addEventListener("change", checkNative);
  update();
  go.btn = btn("Complete listing", out, async () => {
    const me = S.me();
    if (!me) throw new Error("connect a wallet first");
    const c = curOf();
    if (c.itemType === O.ITEM.NATIVE && !S.forceNative && !(await receivesNative(env, me))) throw new Error("turn on receiving from contracts before listing in STRK");
    let v;
    try { v = parseAmount(price.value, await decOf()); } catch (e) { price.el.setAttribute("aria-invalid", "true"); throw new Error(`price: ${e.message}`); }
    if (v === 0n) throw new Error("price: above 0");
    let n = 1n;
    if (col.standard === "erc1155") {
      try { n = BigInt(qty.value.trim()); } catch (e) { throw new Error("quantity: a whole number"); }
      if (n < 1n || n > held) throw new Error(`quantity: 1 to ${held}`);
    }
    const now = await S.chainNow();
    const params = O.listingParams({ offerer: me, nft: { itemType: N.itemTypeOf(col), token: col.evm, id, amount: n }, currency: c, price: v,
      startTime: now - 60n, endTime: now + BigInt(dur.el.value), salt: O.randomSalt() });
    const calls = [];
    if (!(await nftC.isApprovedForAll(me, S.addr))) calls.push(await callOf(nftC, "setApprovalForAll", [S.addr, true], `${col.name}.setApprovalForAll(Seaport, true)`));
    calls.push(await callOf(S.seaport, "validate", [[{ parameters: params, signature: "0x" }]],
      `Seaport.validate([listing: ${info.title} for ${S.price(c, v)}, ${dur.el.selectedOptions[0].textContent}])`));
    await send(S, out, `list ${info.title} for ${S.price(c, v)}`, calls, { done: `${info.title} is listed for ${S.price(c, v)}. It stays in your account until it sells.`,
      next: { label: "See your listings", href: "#/account" } });
  });
  return h("section", { class: "sp-box" }, h("h3", null, "List for sale"),
    h("div", { class: "fform" }, h("div", { class: "fform arow sp-row" }, price.wrap, cur.wrap), col.standard === "erc1155" ? qty.wrap : null, dur.wrap),
    nativeBox, sum, h("div", { class: "sp-acts" }, go.btn),
    h("p", { class: "faint sm" }, "Listing costs one transaction and no signature: Seaport records the order on-chain. The item stays in your account until it sells; cancel any time."),
    h("details", { class: "sp-how" }, h("summary", null, "What the transaction does"),
      h("p", { class: "faint sm" }, "setApprovalForAll(Seaport) when it is missing, then Seaport.validate with your order. A Starknet account cannot make the EIP-712 signature Seaport usually reads, so the order is validated on-chain instead.")));
}

function offerForm(S, col, id, info, out, tusd, tusdBal, rerender) {
  const env = S.env;
  if (!tusd) return h("section", { class: "sp-box" }, h("h3", null, "Make offer"), h("p", { class: "faint sm" }, "Offers are in tUSD, which is not deployed on this network yet."));
  const price = input({ label: "Offer", hint: tusd.symbol, placeholder: "0.0", inputmode: "decimal" });
  const qty = input({ label: "Quantity", value: "1", inputmode: "numeric" });
  const dur = select("Duration", DURATIONS);
  dur.el.value = "259200";
  const me = S.me();
  const bal = h("p", { class: "faint sm" }, me ? (tusdBal === null ? "" : `Balance: ${fmt(tusdBal, tusd.decimals)} ${tusd.symbol}`) : "Connect a wallet to make an offer.");
  const go = btn("Make offer", out, async () => {
    const me = S.me();
    if (!me) throw new Error("connect a wallet first");
    let v;
    try { v = parseAmount(price.value, tusd.decimals); } catch (e) { price.el.setAttribute("aria-invalid", "true"); throw new Error(`offer: ${e.message}`); }
    if (v === 0n) throw new Error("offer: above 0");
    let n = 1n;
    if (col.standard === "erc1155") {
      try { n = BigInt(qty.value.trim()); } catch (e) { throw new Error("quantity: a whole number"); }
      if (n < 1n) throw new Error("quantity: at least 1");
    }
    const balance = await tusd.contract.balanceOf(me);
    if (balance < v) throw new Error(`you hold ${fmt(balance, tusd.decimals)} ${tusd.symbol}, less than the offer`);
    // The allowance covers this offer and your other open tUSD offers.
    const others = S.mine("offer").filter((o) => o.state === "active" && same(o.cls.currency.token, tusd.address)).reduce((s, o) => s + o.cls.price(S.now), 0n);
    const now = await S.chainNow();
    const params = O.offerParams({ offerer: me, nft: { itemType: N.itemTypeOf(col), token: col.evm, id, amount: n }, token: tusd.address, price: v,
      startTime: now - 60n, endTime: now + BigInt(dur.el.value), salt: O.randomSalt() });
    const calls = [...(await approveCalls(env, tusd, S.addr, v + others, "Seaport")),
      await callOf(S.seaport, "validate", [[{ parameters: params, signature: "0x" }]], `Seaport.validate([offer: ${fmt(v, tusd.decimals)} ${tusd.symbol} for ${info.title}, ${dur.el.selectedOptions[0].textContent}])`)];
    await send(S, out, `offer ${fmt(v, tusd.decimals)} ${tusd.symbol} for ${info.title}`, calls);
  }, "btn");
  const kids = [h("h3", null, "Make offer"), h("div", { class: "fform" }, h("div", { class: "fform arow sp-row" }, price.wrap, dur.wrap), col.standard === "erc1155" ? qty.wrap : null),
    me ? bal : null, h("div", { class: "sp-acts" }, me ? go : connectButton("Connect wallet to make an offer")),
    h("p", { class: "faint sm" }, `One transaction. The ${tusd.symbol} stays in your account until the holder accepts; cancel any time.`),
    h("details", { class: "sp-how" }, h("summary", null, "What the transaction does"),
      h("p", { class: "faint sm" }, `${tusd.symbol}.approve(Seaport) when the allowance is short, then Seaport.validate with your offer.`))];
  if (me && tusdBal !== null && tusdBal === 0n) {
    const f = faucetPanel(env, out, rerender);
    if (f) kids.push(f);
  }
  return h("section", { class: "sp-box" }, ...kids);
}

// ---------------------------------------------------------------- actions

async function buy(S, out, o, title) {
  const env = S.env;
  const me = S.me();
  if (!me) throw new Error("connect a wallet first");
  await S.loadReceivers([o]);
  const why = S.blocked(o);
  if (why) throw new Error(why);
  if (same(o.params.offerer, me)) throw new Error("this is your own listing");
  const now = await S.chainNow();
  const p = o.params;
  const price = o.cls.price(now);
  const priceText = S.price(o.cls.currency, price);
  const value = O.nativeValue(p, now);
  const calls = [];
  if (o.cls.currency.itemType === O.ITEM.ERC20) {
    const tok = await tokenInfo(env, o.cls.currency.token);
    const bal = await tok.contract.balanceOf(me);
    if (bal < price) throw new Error(`you hold ${fmt(bal, tok.decimals)} ${tok.symbol}; this costs ${priceText}`);
    calls.push(...(await approveCalls(env, tok, S.addr, price, "Seaport")));
  } else {
    const bal = await ethersOf(env).getBalance(me).catch(() => null);
    if (bal !== null && bal < value) throw new Error(`you hold ${fmt(bal, 18)} ${S.valueSymbol}; this costs ${priceText}`);
  }
  const full = await callOf(S.seaport, "fulfillOrder", [{ parameters: p, signature: "0x" }, O.ZERO32], `Seaport.fulfillOrder(${title}, ${priceText})`, value);
  const bp = O.basicParams(p);
  let main = full;
  if (bp) {
    const basic = await callOf(S.seaport, "fulfillBasicOrder", [bp], `Seaport.fulfillBasicOrder(${title}, ${priceText})`, value);
    main = (await simulates(env, [...calls, basic])) ? basic : full;
  }
  if (!(await confirmDialog({ title: `Buy ${title}?`, confirm: `Buy for ${priceText}`,
    body: [h("p", null, `You pay ${priceText} and receive ${title} in the same transaction. A purchase cannot be undone.`),
      h("p", { class: "faint sm" }, "Your wallet shows the calls and the network fee next.")] }))) return;
  await send(S, out, `buy ${title} for ${priceText}`, [...calls, main], { done: `${title} is in your account.`, next: { label: "See your items", href: "#/account" } });
}

async function accept(S, out, o, col, nftC, title) {
  const me = S.me();
  if (!me) throw new Error("connect a wallet first");
  const now = await S.chainNow();
  const got = S.price(o.cls.currency, o.cls.proceeds(now));
  const calls = [];
  if (!(await nftC.isApprovedForAll(me, S.addr))) calls.push(await callOf(nftC, "setApprovalForAll", [S.addr, true], `${col.name}.setApprovalForAll(Seaport, true)`));
  calls.push(await callOf(S.seaport, "fulfillOrder", [{ parameters: o.params, signature: "0x" }, O.ZERO32], `Seaport.fulfillOrder(offer for ${title}, you receive ${got})`));
  if (!(await confirmDialog({ title: `Sell ${title} for ${got}?`, confirm: `Accept ${got}`,
    body: [h("p", null, `${title} goes to the bidder and you receive ${got} in the same transaction. A sale cannot be undone.`)] }))) return;
  await send(S, out, `accept ${got} for ${title}`, calls, { done: `You sold ${title} and received ${got}.` });
}

async function cancel(S, out, o, title) {
  const me = S.me();
  if (!me) throw new Error("connect a wallet first");
  if (!same(o.params.offerer, me)) throw new Error("only the offerer can cancel");
  const counter = await S.seaport.getCounter(me);
  const what = o.cls.kind === "offer" ? "offer" : "listing";
  await send(S, out, `cancel ${what} of ${title || "item"}`,
    [await callOf(S.seaport, "cancel", [[O.components(o.params, counter)]], `Seaport.cancel([${what}: ${title || "item"}, ${S.price(o.cls.currency, o.cls.price(S.now))}])`)]);
}

// ---------------------------------------------------------------- activity

async function activityRows(S, acts, withItem) {
  const times = await Promise.all(acts.map((a) => S.blockTime(a.block)));
  return Promise.all(acts.map(async (a, i) => h("tr", null,
    h("td", null, tag(a.type), a.accepted ? h("span", { class: "faint sm" }, " offer accepted") : null),
    withItem ? h("td", null, a.type === "cancel-all" ? h("span", { class: "faint sm" }, "every open order of the offerer") : await itemCell(S, a.nft)) : null,
    h("td", { class: "num" }, a.price !== null && a.price !== undefined && a.currency ? S.price(a.currency, a.price) : "-"),
    h("td", null, who(S, a.from)), h("td", null, who(S, a.to)),
    h("td", { class: "sm" }, times[i] ? relTime(times[i]) : `block ${group(a.block)}`),
    h("td", null, txLink(S, a.tx)))));
}

async function activityView(S) {
  const types = select("Event", [["", "All events"], ["sale", "Sales"], ["list", "Listings"], ["offer", "Offers"], ["cancel", "Cancels"]]);
  const body = h("div");
  const draw = async () => {
    const t = types.el.value;
    const acts = S.activity.filter((a) => !t || a.type === t || (t === "cancel" && a.type === "cancel-all")).slice(0, 200);
    body.replaceChildren(table(["Event", "Item", "Price", "From", "To", "Time", "Transaction"], await activityRows(S, acts, true),
      S.activity.length ? "No events of this kind." : emptyState({ icon: "pulse", title: "No activity yet", text: "Listings, offers, sales and cancels appear here as they happen on-chain.", action: { label: "Explore listings", href: "#/" } })));
  };
  types.el.addEventListener("change", draw);
  await draw();
  return h("div", null, h("section", { class: "apanel" }, h("div", { class: "sp-bar" }, h("h2", null, "Activity"), h("div", { class: "sp-filters" }, types.wrap)),
    h("p", { class: "faint sm" }, "From Seaport's OrderValidated, OrderFulfilled, OrderCancelled and CounterIncremented logs, newest first (at most 200)."), body),
    S.txs.children.length ? panel("Transactions", S.txs) : null);
}

// ---------------------------------------------------------------- account

async function accountView(S, rerender) {
  const env = S.env;
  const me = S.me();
  const out = S.txs;
  if (!me) {
    return h("div", { class: "apanel" }, emptyState({ icon: "wallet", title: "Your items, listings and offers", text: "Connect a Starknet wallet to see the ENS names and Uniswap v4 positions you hold, and to list them.", action: connectButton() }),
      ...[faucetPanel(env, out, rerender)].filter(Boolean));
  }
  const tusd = S.tusd ? await tokenInfo(env, S.tusd).catch(() => null) : null;
  const [strk, tb] = await Promise.all([ethersOf(env).getBalance(me).catch(() => null), tusd ? tusd.contract.balanceOf(me).catch(() => null) : null]);
  const bal = tiles([
    ["EVM address (what contracts see)", addrView(env, me, "your EVM address")],
    [S.valueSymbol, strk === null ? "unavailable" : `${fmt(strk, 18, 4)} ${S.valueSymbol}`],
    ...(tusd ? [[tusd.symbol, tb === null ? "unavailable" : `${fmt(tb, tusd.decimals, 4)} ${tusd.symbol}`]] : []),
  ]);

  // Items held, from the configured collections' Transfer logs.
  const held = h("div", null, skeleton("cards", 4));
  (async () => {
    const lists = await Promise.all(S.cols.map(async (c) => (await N.holdings(env, c, me).catch(() => [])).map((x) => ({ col: c, ...x }))));
    const items = lists.flat();
    if (!items.length) {
      held.replaceChildren(emptyState({ icon: "grid", title: "No items in this account", text: "Items from the listed collections show here. Register a .eth name or open a Uniswap v4 position, then list it.",
        action: [{ label: "Register a .eth name", href: "/apps/ens/" }, { label: "Open a v4 position", href: "/apps/uniswap/" }] }));
      return;
    }
    const cards = await Promise.all(items.map(async ({ col, id, amount }) => {
      const info = await N.itemOf(env, col, id);
      const listed = S.live("listing", col.evm, id).find((o) => same(o.params.offerer, me));
      return h("a", { class: "sp-card", href: itemHref(col.evm, id) }, art(col, id, info),
        h("div", { class: "sp-cb" }, h("span", { class: "t", title: info.title }, info.title), h("span", { class: "c" }, col.name, amount > 1n ? ` · ${group(amount)} held` : ""),
          h("span", { class: "p" }, listed ? S.price(listed.cls.currency, listed.cls.price(S.now)) : h("span", { class: "faint" }, "Not listed")),
          h("span", { class: "e" }, listed ? `Ends ${ends(S, listed.params.endTime)}` : "List for sale")));
    }));
    held.replaceChildren(h("div", { class: "sp-grid" }, cards));
  })();

  const orderRows = async (list, kind) => Promise.all(list.map(async (o) => h("tr", null,
    h("td", null, await itemCell(S, o.cls.nft)),
    h("td", { class: "num" }, S.price(o.cls.currency, o.cls.price(S.now))),
    h("td", null, stateText(S, o)),
    h("td", null, o.state === "active" ? ends(S, o.params.endTime) : new Date(Number(o.params.endTime) * 1000).toISOString().slice(0, 10)),
    h("td", null, o.state === "active" || o.state === "upcoming" ? btn("Cancel", out, () => cancel(S, out, o, null), "btn sm") : null))));
  const myL = S.mine("listing"), myO = S.mine("offer");
  // Offers on items you hold.
  const heldOffers = [];
  for (const o of S.live("offer")) {
    if (same(o.params.offerer, me)) continue;
    const col = await N.collectionOf(env, o.cls.nft.token).catch(() => null);
    if (col && (await N.heldBy(env, col, o.cls.nft.id, me)) >= o.cls.nft.amount) heldOffers.push(o);
  }
  const recvRows = await Promise.all(heldOffers.map(async (o) => h("tr", null, h("td", null, await itemCell(S, o.cls.nft)),
    h("td", { class: "num" }, S.price(o.cls.currency, o.cls.price(S.now))), h("td", null, who(S, o.params.offerer)), h("td", null, ends(S, o.params.endTime)),
    h("td", null, h("a", { class: "btn sm", href: itemHref(o.cls.nft.token, o.cls.nft.id) }, "Review")))));

  const openCount = [...myL, ...myO].filter((o) => o.state === "active" || o.state === "upcoming").length;
  const cancelAll = openCount ? h("div", { class: "factions" }, btn(`Cancel all ${group(openCount)} open orders`, out, async () => {
    await send(S, out, "cancel every open listing and offer", [await callOf(S.seaport, "incrementCounter", [], "Seaport.incrementCounter()")]);
  }, "btn sm"), h("span", { class: "faint sm" }, "incrementCounter(): every order you validated so far stops matching its hash.")) : null;

  return h("div", null,
    panel("Balances", bal),
    ...[faucetPanel(env, out, rerender)].filter(Boolean),
    panel("Collected", held),
    panel("Your listings", await table(["Item", "Price", "Status", "Expires", ""], await orderRows(myL, "listing"), "You have no listings. Open an item you hold to list it.")),
    panel("Offers made", await table(["Item", "Price", "Status", "Expires", ""], await orderRows(myO, "offer"), "You have made no offers.")),
    panel("Offers received", table(["Item", "Price", "From", "Expires", ""], recvRows, "No open offers on items you hold.")),
    ...(cancelAll ? [panel("Cancel all", cancelAll)] : []),
    txPanel(out));
}

function stateText(S, o) {
  const t = {
    active: o.issue ? `Not fillable: ${o.issue}` : "Active", filled: o.cls.kind === "offer" ? "Accepted" : "Sold", cancelled: "Cancelled", expired: "Expired",
    upcoming: "Not started", stale: "Cancelled (cancel all)", unvalidated: "Not validated",
  }[o.state] || o.state || "unknown";
  return h("span", { class: o.state === "active" && !o.issue ? "vok" : o.state === "active" ? "vbad" : "faint" }, t);
}
