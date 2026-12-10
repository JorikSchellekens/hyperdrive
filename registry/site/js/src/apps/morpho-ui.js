// Small layout pieces of the Morpho app: stat rows, key/value tiles with
// sans labels, skeleton rows, an action card with modes, amount boxes with
// the token's mark, balance and Max, before/after previews, the LTV bar and
// health factor text. Styles: the Morpho section of static/style.css.

import { h, fmt, fmtPlain, parseAmount } from "./common.js";
import { tokenMark, pairMarks } from "./uniswap-icons.js";

export { tokenMark, pairMarks };

/// A row of headline numbers: [[label, value, title?]].
export function stats(pairs) {
  return h("div", { class: "mstats2" }, pairs.filter(Boolean).map(([k, v, t]) => h("div", { title: t || null }, h("span", null, k), h("b", null, v))));
}

/// Key/value tiles with sans labels: [[label, value]].
/// TODO(common.js): agent A's shared tiles() gets sans labels; use it then.
export function mtiles(pairs) {
  return h("dl", { class: "mtiles" }, pairs.filter(Boolean).map(([k, v]) => h("div", null, h("dt", null, k), h("dd", null, v))));
}

/// Placeholder rows while a view reads the chain.
/// TODO(common.js): agent A adds a shared skeleton; use it once it lands.
export function skel(rows = 3, label = "Loading") {
  return h("div", { class: "mskel", role: "status", "aria-label": label },
    h("div", { class: "mskhead" }, h("i"), h("i"), h("i"), h("i")),
    [...Array(rows)].map(() => h("div", { class: "mskrow" }, h("i"), h("i"), h("i"), h("i"))));
}

/// An empty state: a line and an optional action.
export function empty(text, ...actions) {
  return h("div", { class: "mempty" }, h("p", null, text), actions.length ? h("div", { class: "mempty-act" }, ...actions) : null);
}

/// Clicks the wallet bar's connect button (the page's one connect flow).
export function connect() {
  const b = document.querySelector("#app-wallet button.btn.primary");
  if (b) { b.scrollIntoView({ block: "center" }); b.click(); }
}

/// A token's mark and symbol.
export function tok(t, size = 20) {
  return h("span", { class: "mtok" }, tokenMark(t, size), h("span", null, t.symbol));
}

/// A card with mode buttons (Supply / Withdraw ...): modes [[key, label, build()]].
/// build() returns the mode's body; it is built when the mode opens.
export function modeCard(modes, initial) {
  const body = h("div", { class: "mbody" });
  const btns = modes.map(([key, label, build]) => {
    const b = h("button", { type: "button", role: "tab", "aria-pressed": "false", "data-mode": key }, label);
    b.addEventListener("click", () => open(key));
    return [key, b, build];
  });
  const open = (key) => {
    for (const [k, b, build] of btns) {
      b.setAttribute("aria-pressed", String(k === key));
      if (k === key) body.replaceChildren(build());
    }
  };
  const card = h("section", { class: "mcard" }, h("div", { class: "mmodes", role: "tablist", "aria-label": "Action" }, btns.map(([, b]) => b)), body);
  open(initial && modes.some(([k]) => k === initial) ? initial : modes[0][0]);
  return { card, open };
}

/// An amount box: label, then the amount and the token, then the wallet (or
/// position) amount and Max. maxOf resolves to a bigint or null.
/// get() -> bigint (throws on bad text), opt() -> bigint or 0 for empty.
export function amountField(label, token, maxOf, balanceText) {
  const el = h("input", { class: "mamt", inputmode: "decimal", placeholder: "0", autocomplete: "off", spellcheck: "false", "aria-label": label });
  const bal = h("span", { class: "mbal" }, balanceText || "");
  const max = maxOf ? h("button", { type: "button", class: "mmax" }, "Max") : null;
  if (max) {
    max.addEventListener("click", async () => {
      const m = await maxOf();
      if (m !== null && m !== undefined) {
        el.value = fmtPlain(m, token.decimals);
        el.dispatchEvent(new Event("input"));
      }
    });
  }
  const wrap = h("div", { class: "mfield" },
    h("label", { class: "mlbl" }, label),
    h("div", { class: "mrow" }, el, h("span", { class: "mpill" }, tokenMark(token, 22), token.symbol)),
    h("div", { class: "msub" }, bal, max));
  wrap.addEventListener("click", (e) => { if (!e.target.closest("button")) el.focus(); });
  const f = { el, wrap };
  f.setBalance = (t) => bal.replaceChildren(t || "");
  f.get = async () => {
    try {
      return parseAmount(el.value, token.decimals);
    } catch (e) {
      el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: ${e.message}`);
    }
  };
  f.opt = async () => (el.value.trim() ? f.get() : 0n);
  el.addEventListener("input", () => el.removeAttribute("aria-invalid"));
  return f;
}

/// Before/after rows: [[label, before, after?]]; after omitted or equal shows one value.
export function preview(rows) {
  return h("dl", { class: "mprev" }, rows.filter(Boolean).flatMap(([k, a, b]) => [
    h("dt", null, k),
    h("dd", null, b === undefined || b === null || textOf(a) === textOf(b) ? a : [h("span", { class: "faint" }, a), h("span", { class: "arr", "aria-label": "becomes" }, " → "), b]),
  ]));
}
const textOf = (x) => (x instanceof Node ? x.textContent : String(x));

/// Health factor text with its level: ok >= 1.5, warn >= 1.1, bad below.
export function hfText(factor) {
  if (factor === null || factor === undefined) return h("span", { class: "faint" }, "no debt");
  const cls = factor >= 1.5 ? "hf ok" : factor >= 1.1 ? "hf warn" : "hf bad";
  return h("span", { class: cls }, factor >= 100 ? "> 100" : factor.toFixed(2));
}

/// LTV as a bar from 0 to 100%, with a mark at the LLTV.
export function ltvBar(ltv, lltv) {
  const l = Number(BigInt(lltv)) / 1e18;
  const v = ltv === null || ltv === undefined ? 0 : Math.min(ltv, 1);
  const level = ltv === null ? "" : ltv >= l ? " bad" : ltv >= l * 0.9 ? " warn" : "";
  const bar = h("div", { class: "ltvbar" + level, role: "img", "aria-label": `LTV ${ltv === null ? "0" : (ltv * 100).toFixed(2)}% of LLTV ${(l * 100).toFixed(2)}%` },
    h("i"), h("b"), h("span", { class: "lbl" }, `LLTV ${fmt(BigInt(lltv) * 100n, 18, 2)}%`));
  bar.querySelector("i").style.width = `${(v * 100).toFixed(2)}%`;
  bar.querySelector("b").style.left = `${(l * 100).toFixed(2)}%`;
  bar.querySelector(".lbl").style.left = `${(l * 100).toFixed(2)}%`;
  return bar;
}

/// A clickable table row that goes to `href`.
export function linkRow(href, cells, cls) {
  const tr = h("tr", { class: "mrow" + (cls ? " " + cls : ""), tabindex: "0", role: "link" }, cells);
  tr.addEventListener("click", (e) => { if (!e.target.closest("a, button")) location.hash = href; });
  tr.addEventListener("keydown", (e) => { if (e.key === "Enter") location.hash = href; });
  return tr;
}

/// A table that stacks into cards on narrow screens (labels from the heads).
export function table(heads, rows, nums = []) {
  for (const tr of rows) {
    [...tr.children].forEach((td, i) => {
      if (heads[i] && i > 0) td.setAttribute("data-label", heads[i]);
      if (nums.includes(i)) td.classList.add("num");
    });
  }
  return h("div", { class: "table rtable mtable" }, h("table", null,
    h("thead", null, h("tr", null, heads.map((t, i) => h("th", { scope: "col", class: nums.includes(i) ? "num" : null }, t)))),
    h("tbody", null, rows)));
}

/// One action of a card: fields, a live preview, a submit button and one
/// line under it that says why the button is off. render() (sync or async)
/// -> { preview, label, block }: block true disables the button, a string
/// also says why. submit() sends. Without a wallet the button connects one.
export function actionForm({ fields, render, submit, noWallet, errOf }) {
  const pv = h("div", { class: "mpreview" });
  const err = h("p", { class: "note err mwhy", "aria-live": "polite" });
  const btn = h("button", { type: "button", class: "btn primary mbtn" });
  let seq = 0, busy = false;
  const update = async () => {
    const my = ++seq;
    let r;
    try {
      r = await render();
    } catch (e) {
      r = { preview: "", label: btn.textContent || "Send", block: errOf(e) };
    }
    if (my !== seq || busy) return;
    err.replaceChildren();
    pv.replaceChildren(r.preview || "");
    // Nothing typed yet: say so on the button (unless the mode is closed: keep).
    const blank = r.block === true && !r.keep && fields.every((f) => !f.el.value.trim());
    btn.textContent = noWallet ? "Connect wallet" : blank ? "Enter an amount" : r.label;
    btn.disabled = !noWallet && !!r.block;
    if (r.block && r.block !== true) err.textContent = r.block;
  };
  for (const f of fields) f.el.addEventListener("input", update);
  btn.addEventListener("click", async () => {
    if (noWallet) return connect();
    busy = true;
    btn.disabled = true;
    const t = btn.textContent;
    btn.textContent = "Confirm in your wallet…";
    btn.classList.add("busy");
    err.replaceChildren();
    try {
      await submit();
    } catch (e) {
      err.textContent = errOf(e);
    } finally {
      busy = false;
      btn.classList.remove("busy");
      btn.textContent = t;
      btn.disabled = false;
    }
  });
  update();
  return h("div", { class: "mform" }, fields.map((f) => f.wrap), pv, btn, err);
}
