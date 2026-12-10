// Cross-app design system: the components every /apps/ page shares. DOM
// only (no ethers), so the app shell (apps.js) loads it with the page;
// apps/common.js re-exports all of it, so app modules import from there.
// Styles: the "Design system" section of static/style.css.
//
//   tiles(pairs, opts)        label/value tiles. pairs: [label, value, sub?]
//                             (falsy entries are skipped). Labels are sans
//                             sentence case; values are nodes or text. Use
//                             addrView/mono only for addresses.
//                             opts: { big: true } headline stat row,
//                                   { cols: n } fixed column count (default:
//                                   full rows, at most 5; 2 on phones).
//   emptyState(opts)          { icon, title, text, action } -> one centred
//                             block: icon, one line, one primary action.
//                             action: { label, href } | { label, onclick } | Node,
//                             or an array of those (the first is primary).
//                             icon: a name of icon() or a Node (ENS avatars).
//   skeleton(kind, n)         shimmer placeholders while reading the chain.
//                             kind: "lines" | "tiles" | "table" | "cards".
//   toast(text, opts)         { kind: "pending"|"ok"|"bad"|"info", timeout }
//                             -> { update(text, kind, link), close() }. txRow in
//                             common.js raises one per transaction.
//   icon(name)                SVG icon: chevron, close, check, alert, wallet,
//                             inbox, external, drop, swap, plus, tag, grid,
//                             pulse, vote.
//   tokenIcon(symbol, size)   STRK and tUSD drawn here; a vault share of tUSD
//                             (symbol ending in tUSD) gets the tUSD mark with
//                             a ring; other tokens get a letter disc (pass a
//                             logo url to show an image).
//   netPill(name)             the "Sepolia testnet" pill of the app header.
//   connectButton(text, cls)  "Connect wallet" call to action: opens the
//                             header's wallet menu. openWallet() does the
//                             same from code.

import { h } from "../ui.js";

const SVG = {
  chevron: '<path d="m4 6 4 4 4-4"/>',
  close: '<path d="m4 4 8 8M12 4l-8 8"/>',
  check: '<path d="m3.5 8.5 3 3 6-7"/>',
  alert: '<circle cx="8" cy="8" r="6.2"/><path d="M8 4.8v3.8M8 10.9v.1"/>',
  wallet: '<rect x="2" y="4" width="12" height="9" rx="2"/><path d="M2 6.5h12M10.5 9.5h1"/><path d="M4 4V3.5A1.5 1.5 0 0 1 5.5 2H11"/>',
  inbox: '<path d="M2 9.5 3.8 3.6A1.5 1.5 0 0 1 5.2 2.5h5.6a1.5 1.5 0 0 1 1.4 1.1L14 9.5v2.5a1.5 1.5 0 0 1-1.5 1.5h-9A1.5 1.5 0 0 1 2 12z"/><path d="M2 9.5h3.5l1 1.5h3l1-1.5H14"/>',
  external: '<path d="M9 3h4v4M13 3 7.5 8.5M11.5 9.5V12a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V5.5a1 1 0 0 1 1-1h2.5"/>',
  drop: '<path d="M8 2.2s4.3 4.6 4.3 7.5a4.3 4.3 0 0 1-8.6 0C3.7 6.8 8 2.2 8 2.2Z"/>',
  swap: '<path d="M4.5 2.5v11M2 11l2.5 2.5L7 11M11.5 13.5v-11M9 5l2.5-2.5L14 5"/>',
  plus: '<path d="M8 3v10M3 8h10"/>',
  tag: '<path d="M2.5 8V3a.5.5 0 0 1 .5-.5h5l6 6-5.5 5.5z"/><circle cx="5.5" cy="5.5" r="1"/>',
  grid: '<rect x="2.5" y="2.5" width="4.5" height="4.5" rx="1"/><rect x="9" y="2.5" width="4.5" height="4.5" rx="1"/><rect x="2.5" y="9" width="4.5" height="4.5" rx="1"/><rect x="9" y="9" width="4.5" height="4.5" rx="1"/>',
  pulse: '<path d="M1.5 8h3l2-4.5 3 9 2-4.5h3"/>',
  vote: '<rect x="2.5" y="7" width="11" height="6.5" rx="1.5"/><path d="M5 7V3.5h6V7M6.5 5h3"/>',
};

/// An inline SVG icon (16 px grid, currentColor stroke).
export function icon(name, cls = "") {
  const s = h("span", { class: `ico ${cls}`.trim(), "aria-hidden": "true" });
  s.innerHTML = `<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">${SVG[name] || ""}</svg>`;
  return s;
}

/// Label/value tiles: the one stat component of the apps. Write labels in
/// sentence case ("Total supply", not "totalSupply"); they render as given.
export function tiles(pairs, opts = {}) {
  const list = pairs.filter(Boolean);
  // Desktop columns: { cols } as given, else full rows (6 tiles: 3 + 3, not 5 + 1).
  const n = list.length;
  const cols = opts.cols || (n <= 5 ? n : n % 4 === 0 ? 4 : n % 3 === 0 ? 3 : 4);
  return h("div", { class: `tiles bal${opts.big ? " big" : ""}`, style: `--cols:${Math.max(cols, 1)}` }, list.map(([k, v, sub]) =>
    h("div", { class: "tile" }, h("div", { class: "k" }, k), h("div", { class: "v" }, v), sub ? h("div", { class: "s" }, sub) : null)));
}

/// The empty state of a list: icon, one line, one primary action.
export function emptyState({ icon: ic = "inbox", title, text, action } = {}) {
  const one = (a, i) => {
    const cls = i === 0 ? "btn primary sm" : "btn sm";
    if (a instanceof Node) return a;
    if (a && a.href) return h("a", { class: cls, href: a.href }, a.label);
    if (a) return h("button", { type: "button", class: cls, onclick: a.onclick }, a.label);
    return null;
  };
  const acts = (Array.isArray(action) ? action : [action]).filter(Boolean).map(one);
  const lead = ic instanceof Node ? h("span", { class: "estate-ico own" }, ic) : icon(ic, "estate-ico");
  return h("div", { class: "estate" }, lead, title ? h("p", { class: "estate-t" }, title) : null,
    text ? h("p", { class: "estate-x" }, text) : null, acts.length ? h("div", { class: "estate-acts" }, acts) : null);
}

/// Shimmer placeholders with the shape of what is loading.
export function skeleton(kind = "lines", n = 3) {
  const bar = (w) => h("span", { class: "skel", style: w ? `width:${w}` : null });
  if (kind === "tiles") {
    return h("div", { class: "tiles", "aria-busy": "true" }, Array.from({ length: n }, () => h("div", { class: "tile" }, bar("40%"), bar("70%"))));
  }
  if (kind === "table") {
    return h("div", { class: "skel-table", "aria-busy": "true" }, Array.from({ length: n }, () => h("div", { class: "skel-row" }, bar("28%"), bar("18%"), bar("14%"), bar("10%"))));
  }
  if (kind === "cards") {
    return h("div", { class: "skel-cards", "aria-busy": "true" }, Array.from({ length: n }, () => h("div", { class: "skel-card" }, h("span", { class: "skel skel-art" }), bar("70%"), bar("45%"))));
  }
  return h("div", { class: "skel-lines", "aria-busy": "true" }, Array.from({ length: n }, (_, i) => bar(i === n - 1 ? "55%" : "100%")));
}

let stack = null;
/// A toast in the bottom-right stack. Pending toasts stay; ok and info
/// close after `timeout` ms (default 7000); bad stays until closed.
export function toast(text, { kind = "info", timeout = 7000, link = null } = {}) {
  if (!stack || !stack.isConnected) {
    stack = h("div", { class: "toasts", role: "status", "aria-live": "polite" });
    document.body.append(stack);
  }
  const msg = h("span", { class: "toast-x" });
  const lead = h("span", { class: "toast-i" });
  const close = h("button", { type: "button", class: "toast-c", "aria-label": "Close" }, icon("close"));
  const el = h("div", { class: "toast" }, lead, msg, close);
  let timer = null;
  const api = {
    update(t, k = kind, l = null) {
      kind = k;
      el.className = `toast ${k}`;
      lead.replaceChildren(k === "pending" ? h("span", { class: "spin" }) : icon(k === "ok" ? "check" : k === "bad" ? "alert" : "check"));
      msg.replaceChildren(t, ...(l ? [" ", h("a", { href: l, target: "_blank", rel: "noopener" }, "View")] : []));
      clearTimeout(timer);
      if ((k === "ok" || k === "info") && timeout) timer = setTimeout(api.close, timeout);
      return api;
    },
    close() {
      clearTimeout(timer);
      el.remove();
    },
  };
  close.addEventListener("click", api.close);
  stack.append(el);
  return api.update(text, kind, link);
}

// Our own token marks (no copied brand assets): STRK a four-point star on
// the site's indigo, tUSD a dollar sign on green.
const TOKEN_SVG = {
  STRK: '<circle cx="16" cy="16" r="16" fill="#25228c"/><path d="M16 6.5c1 6.6 2.9 8.5 9.5 9.5-6.6 1-8.5 2.9-9.5 9.5-1-6.6-2.9-8.5-9.5-9.5 6.6-1 8.5-2.9 9.5-9.5Z" fill="#fff"/><circle cx="23.5" cy="9" r="1.6" fill="#ffb49a"/>',
  RING: '<circle cx="16" cy="16" r="13" fill="none" stroke="#fff" stroke-opacity=".55" stroke-width="1.4" stroke-dasharray="2.2 2.2"/>',
  TUSD: '<circle cx="16" cy="16" r="16" fill="#0b7a5a"/><path d="M19.8 11.6c-.6-1.4-2-2.1-3.8-2.1-2.2 0-3.8 1.1-3.8 2.9 0 4 7.8 2.3 7.8 6.4 0 1.9-1.7 3.1-4 3.1-2 0-3.5-.9-4.1-2.4M16 7.5v2M16 22v2.5" fill="none" stroke="#fff" stroke-width="2.1" stroke-linecap="round"/>',
};

/// A token's icon: drawn for STRK and tUSD, an image for a logo url, else a letter disc.
export function tokenIcon(symbol, size = 20, logo = null) {
  const sym = String(symbol || "?");
  const key = sym.toUpperCase();
  const el = h("span", { class: "tok", style: `--t:${size}px`, "aria-hidden": "true" });
  if (TOKEN_SVG[key] && key !== "RING") el.innerHTML = `<svg viewBox="0 0 32 32">${TOKEN_SVG[key]}</svg>`;
  else if (/^[A-Za-z]+TUSD$/.test(key)) el.innerHTML = `<svg viewBox="0 0 32 32">${TOKEN_SVG.TUSD.replace("/>", "/>" + TOKEN_SVG.RING)}</svg>`;
  else if (logo) el.append(h("img", { src: logo, alt: "", width: size, height: size }));
  else {
    el.classList.add("letter");
    el.textContent = (sym.match(/[A-Za-z0-9]/) || ["?"])[0].toUpperCase();
  }
  return el;
}

// The header's wallet menu, registered by apps.js (setWalletOpener).
let opener = null;
export function setWalletOpener(fn) {
  opener = fn;
}

/// Open the header's "Connect wallet" menu (no-op when connected).
export function openWallet() {
  if (opener) return opener();
  const b = document.querySelector("#app-wallet button.btn.primary");
  if (b) b.click();
}

/// A button that opens the header's wallet menu. Use it for every
/// "Connect wallet" call to action inside an app. It carries
/// data-open-wallet, so the click that opens the menu does not also count
/// as a click outside it (which closes the menu).
export function connectButton(text = "Connect wallet", cls = "btn primary sm") {
  return h("button", { type: "button", class: cls, "data-open-wallet": "", onclick: () => openWallet() }, text);
}

// ---------------------------------------------------------------- tables
//
// One table pattern for every app (CSS: ".rtable" in style.css). Tablet and
// desktop show a table with right-aligned tabular numbers; phones (720 px
// and below) show each row as a card: the "pri" cell is the card title, a
// "tag" cell sits beside it, the other cells are label-over-value pairs two
// per line, "wide" cells take a full line, "act" cells are a full-width
// action row and "lo" cells are left out. "lo-md" cells are left out on
// tablets (721 to 960 px), where a wide table would not fit.
//
//   dataTable(head, rows, opts)  head: ["Label" | { label, num, role }],
//                                rows: <tr> nodes. Sets each cell's
//                                data-label and role class from its column.
//                                opts: { cls, empty } (empty: shown instead
//                                of the table when rows is empty).
//   stackTable(wrap, roles)      the same for a table built elsewhere:
//                                labels from its <th>s; roles: { index: role }.

function labelRow(tr, cols) {
  let i = 0;
  for (const td of tr.children) {
    const c = cols[i];
    i += Number(td.getAttribute("colspan") || 1);
    if (!c || td.hasAttribute("colspan")) continue;
    if (c.label && !td.hasAttribute("data-label")) td.setAttribute("data-label", c.label);
    if (c.num) td.classList.add("num");
    for (const r of String(c.role || "").split(" ").filter(Boolean)) td.classList.add(r);
  }
}

/// A data table that stacks into cards on phones (see above).
export function dataTable(head, rows, opts = {}) {
  if (!rows.length && opts.empty !== undefined) return opts.empty instanceof Node ? opts.empty : h("div", { class: "empty" }, opts.empty);
  const cols = head.map((c) => (typeof c === "string" || c === null ? { label: c || "" } : c));
  for (const tr of rows) labelRow(tr, cols);
  return h("div", { class: `table rtable${opts.cls ? " " + opts.cls : ""}` }, h("table", { class: opts.tableCls || null },
    h("thead", null, h("tr", null, cols.map((c) => h("th", { scope: "col", class: [c.num ? "num" : "", ...String(c.role || "").split(" ").filter((r) => r.startsWith("lo"))].join(" ").trim() || null }, c.label)))),
    h("tbody", null, rows)));
}

/// Give a table built elsewhere the card layout on phones.
export function stackTable(wrap, roles = {}) {
  const ths = [...wrap.querySelectorAll("thead th")];
  const cols = ths.map((th, i) => ({ label: th.textContent.trim(), num: th.classList.contains("num"), role: roles[i] || "" }));
  ths.forEach((th, i) => { for (const r of String(roles[i] || "").split(" ")) if (r.startsWith("lo")) th.classList.add(r); });
  for (const tr of wrap.querySelectorAll("tbody tr")) labelRow(tr, cols);
  wrap.classList.add("table", "rtable");
  return wrap;
}

/// The network pill of the app header.
export function netPill(name) {
  return h("span", { class: "netpill" }, h("span", { class: "dot" }), name);
}
