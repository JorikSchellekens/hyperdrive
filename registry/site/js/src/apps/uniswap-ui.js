// Uniswap v4 app: small UI pieces shared by its views. Token marks are
// drawn in uniswap-icons.js (STRK, tUSD, and a hued letter disc for others).

import { h, fmt, runBatch, short, errText, account, parseAmount, fmtPlain, emptyState, skeleton as dsSkeleton } from "./common.js";
import { ERRORS } from "./uniswap-data.js";
import { tokenMark, pairMarks, icon, CHEVRON, CLOSE } from "./uniswap-icons.js";

export { h, short, errText, account, parseAmount, fmtPlain };

// ---------------------------------------------------------------- numbers

/// A token amount for display: 2 decimals from 1,000, 4 from 1, else 6 significant digits.
export function fmtAmt(v, token) {
  v = BigInt(v);
  const d = token.decimals;
  const a = v < 0n ? -v : v;
  const one = 10n ** BigInt(d);
  if (a === 0n) return "0";
  if (a >= 1000n * one) return fmt(v, d, 2);
  if (a >= one) return fmt(v, d, 4);
  // Below 1: keep 6 significant digits.
  const s = a.toString().padStart(d, "0");
  const lead = s.length > d ? 0 : s.search(/[1-9]/);
  return fmt(v, d, Math.min(d, lead + 6));
}

/// A float price or ratio with 6 significant digits.
export function fmtNum(x) {
  if (x === null || x === undefined || !isFinite(x)) return "-";
  if (x === 0) return "0";
  const a = Math.abs(x);
  if (a >= 1e15 || a < 1e-9) return x.toExponential(3);
  if (a >= 1e6) return Math.round(x).toLocaleString("en-US");
  return Number(x.toPrecision(6)).toLocaleString("en-US", { maximumSignificantDigits: 6 });
}

/// Liquidity units (a raw uint128): digit groups below 10^12, else 3 significant digits and the exponent.
export function fmtL(L) {
  L = BigInt(L);
  if (L < 10n ** 12n) return L.toLocaleString("en-US");
  return Number(L).toExponential(2).replace("e+", "e");
}

export function fmtPct(f) {
  if (f === null || f === undefined || !isFinite(f)) return "-";
  if (f > 0 && f < 0.0001) return "<0.01%";
  return `${(f * 100).toFixed(2)}%`;
}

export function deadline(ctx) {
  return BigInt(Math.floor(Date.now() / 1000) + ctx.settings.deadlineMin * 60);
}

// ---------------------------------------------------------------- tokens

export function tokenIcon(t, sm) {
  return tokenMark(t, sm === true ? 20 : sm || 26);
}

export function pairIcons(a, b, sm) {
  return pairMarks(a, b, sm === true ? 20 : sm || 26);
}

/// An amount with the token's mark: "[icon] 1.5 STRK".
export function tokAmt(v, t, size = 18) {
  return h("span", { class: "uni-tamt" }, tokenMark(t, size), h("span", null, `${fmtAmt(v, t)} ${t.label}`));
}

/// A figure in a pool's quote token (a float): "1,234.56 tUSD".
export function fmtQ(x, t) {
  if (x === null || x === undefined || !isFinite(x)) return "-";
  const a = Math.abs(x);
  const s = a === 0 ? "0" : a >= 1000 ? x.toLocaleString("en-US", { maximumFractionDigits: 0 })
    : a >= 1 ? x.toLocaleString("en-US", { maximumFractionDigits: 2 })
      : a < 0.0001 ? "<0.0001" : Number(x.toPrecision(3)).toLocaleString("en-US", { maximumSignificantDigits: 3 });
  return `${s} ${t.label}`;
}

/// A disclosure for protocol values a user rarely needs (ticks, raw liquidity).
export function rawDetails(title, rows) {
  return h("details", { class: "uni-raw" }, h("summary", null, title),
    h("dl", { class: "uni-dl" }, rows.filter(Boolean).flatMap(([k, v]) => [h("dt", null, k), h("dd", { class: "mono" }, v)])));
}

/// The token's symbol with a tag for a native link or the native value.
export function tokenName(t) {
  return [h("span", null, t.symbol), t.native ? h("span", { class: "uni-tag" }, "native") : t.link ? h("span", { class: "uni-tag" }, "ERC20") : null];
}

export function pairName(pl) {
  return `${pl.t0.label} / ${pl.t1.label}`;
}

/// The token button of an amount box: "Select token" when empty.
export function tokenButton(t, onclick) {
  if (!t) return h("button", { type: "button", class: "uni-tok empty", onclick }, "Select token", icon(CHEVRON, "chev"));
  return h("button", { type: "button", class: "uni-tok", onclick, "aria-label": `Token: ${t.label}. Change` }, tokenIcon(t), h("span", null, t.label), icon(CHEVRON, "chev"));
}

// ---------------------------------------------------------------- dialogs

/// A modal dialog: returns { dlg, body, close }. It is removed on close.
export function modal(title) {
  const body = h("div", { class: "uni-dlgbody" });
  const dlg = h("dialog", { class: "uni-dlg", "aria-label": title },
    h("div", { class: "uni-dlghead" }, h("h2", null, title), h("button", { type: "button", class: "uni-x", "aria-label": "Close", onclick: () => dlg.close() }, icon(CLOSE))), body);
  dlg.addEventListener("close", () => dlg.remove());
  dlg.addEventListener("click", (e) => { if (e.target === dlg) dlg.close(); });
  document.body.append(dlg);
  dlg.showModal();
  return { dlg, body, close: () => dlg.close() };
}

/// The token selector: search by symbol, name or address (an address not in the
/// list is read on chain and offered). Resolves to a token, or null.
export function pickToken(ctx, { disabled } = {}) {
  return new Promise((resolve) => {
    const { dlg, body, close } = modal("Select a token");
    let chosen = null;
    dlg.addEventListener("close", () => resolve(chosen));
    const q = h("input", { class: "uni-search", type: "text", placeholder: "Search name, symbol or paste an address", autocomplete: "off", spellcheck: "false", "aria-label": "Search tokens" });
    const chips = h("div", { class: "uni-chips" });
    const list = h("div", { class: "uni-list", role: "listbox" }, h("p", { class: "uni-loading" }, "Reading tokens…"));
    body.append(q, chips, list);
    const pick = (t) => { chosen = t; close(); };
    const isOff = (t) => disabled && disabled.address.toLowerCase() === t.address.toLowerCase();
    let all = [];
    const balances = new Map();
    const me = account(ctx.env);
    const row = (t) => {
      const bal = h("span", { class: "bal" }, me ? "…" : "");
      if (me) {
        const k = t.address.toLowerCase();
        if (!balances.has(k)) balances.set(k, ctx.store.balance(t).catch(() => null));
        balances.get(k).then((b) => { bal.textContent = b === null ? "-" : fmtAmt(b, t); });
      }
      return h("button", { type: "button", class: "uni-item", role: "option", disabled: isOff(t), onclick: () => pick(t), "data-addr": t.address },
        tokenIcon(t), h("span", { style: "min-width:0" }, h("div", null, tokenName(t)), h("div", { class: "nm" }, t.native ? t.name : `${t.name || t.symbol} · ${short(t.address)}`)), bal);
    };
    const render = async () => {
      const s = q.value.trim().toLowerCase();
      const hits = all.filter((t) => !s || t.symbol.toLowerCase().includes(s) || (t.name || "").toLowerCase().includes(s) || t.address.toLowerCase() === s || t.label.toLowerCase().includes(s));
      list.replaceChildren(...hits.map(row));
      if (!hits.length && /^0x[0-9a-fA-F]{40}$/.test(q.value.trim())) {
        list.replaceChildren(h("p", { class: "uni-loading" }, "Reading the token…"));
        try {
          const t = await ctx.store.currency(q.value.trim());
          ctx.store.extra.set(t.address.toLowerCase(), t);
          list.replaceChildren(row(t), h("p", { class: "faint sm", style: "padding:6px 16px" }, "Not in the list: read from the chain. Check the address before you trade it."));
        } catch (e) {
          list.replaceChildren(h("p", { class: "uni-loading" }, `No ERC20 at this address: ${errText(e)}`));
        }
      } else if (!hits.length) list.replaceChildren(h("p", { class: "uni-loading" }, "No tokens found."));
    };
    q.addEventListener("input", render);
    ctx.store.tokenList().then((ts) => {
      all = ts;
      chips.replaceChildren(...ts.slice(0, 5).map((t) => h("button", { type: "button", class: "uni-chip", disabled: isOff(t), onclick: () => pick(t) }, tokenIcon(t, true), t.label)));
      render();
    }, (e) => list.replaceChildren(h("p", { class: "note err" }, `Could not read the tokens: ${errText(e)}`)));
    q.focus();
  });
}

// ---------------------------------------------------------------- states

export const loading = (text) => h("p", { class: "uni-loading", role: "status" }, text);

/// Placeholder rows while a table or card reads the chain: the shared skeleton.
export function skeleton(rows = 3, label = "Loading") {
  const s = dsSkeleton("table", rows);
  s.setAttribute("role", "status");
  s.setAttribute("aria-label", label);
  return s;
}

export function errorBox(text, retry) {
  return h("div", { class: "uni-err", role: "alert" }, h("span", null, text), retry ? h("button", { type: "button", class: "btn sm", onclick: retry }, "Retry") : null);
}

/// An empty state: the shared emptyState (icon, title, one line, actions).
export function emptyBox(title, text, ...actions) {
  return emptyState({ icon: /^Connect/.test(title) ? "wallet" : "inbox", title, text, action: actions });
}

// ---------------------------------------------------------------- transactions

/// Send calls as one wallet transaction; the pending, sent (with an explorer
/// link) and confirmed or reverted states show in `box`, under the button that
/// sent it, and a copy goes to the page's activity list once settled. Then the
/// page's data is read again.
export async function submit(ctx, box, label, calls, opts = {}) {
  const rc = await runBatch(ctx.env, box, label, calls, ERRORS, opts);
  const row = box.firstElementChild;
  if (row) ctx.activity.prepend(row.cloneNode(true));
  while (box.children.length > 2) box.lastElementChild.remove();
  if (rc) await ctx.refresh();
  return rc;
}
