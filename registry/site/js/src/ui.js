// Small DOM helpers and value rendering shared by the explorer tabs.

import { checksum } from "./abi.js";

export function h(tag, attrs, ...kids) {
  const el = document.createElement(tag);
  if (attrs) {
    for (const [k, v] of Object.entries(attrs)) {
      if (v === null || v === undefined || v === false) continue;
      if (k === "class") el.className = v;
      else if (k === "text") el.textContent = v;
      else if (k === "html") el.innerHTML = v;
      else if (k.startsWith("on")) el.addEventListener(k.slice(2), v);
      else if (v === true) el.setAttribute(k, "");
      else el.setAttribute(k, v);
    }
  }
  for (const k of kids.flat(Infinity)) {
    if (k === null || k === undefined || k === false) continue;
    el.append(k instanceof Node ? k : document.createTextNode(String(k)));
  }
  return el;
}

export const COPY_SVG =
  '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><rect x="5.5" y="5.5" width="8" height="8" rx="1.5"/><path d="M10.5 5.5V3.5a1 1 0 0 0-1-1h-6a1 1 0 0 0-1 1v6a1 1 0 0 0 1 1h2"/></svg>';

export function copyBtn(text, label) {
  return h("button", { class: "copy", type: "button", "data-copy": text, "aria-label": `Copy ${label}`, html: COPY_SVG });
}

export function short(a) {
  if (!a) return "";
  return a.length <= 14 ? a : `${a.slice(0, 6)}…${a.slice(-4)}`;
}

/// Digit groups for display: 1234567 -> 1,234,567.
export function group(v) {
  const s = v.toString();
  const neg = s.startsWith("-");
  const d = neg ? s.slice(1) : s;
  return (neg ? "-" : "") + d.replace(/\B(?=(\d{3})+(?!\d))/g, ",");
}

/// value / 10^decimals as exact decimal text.
export function units(v, decimals) {
  const neg = v < 0n;
  let x = neg ? -v : v;
  const base = 10n ** BigInt(decimals);
  const int = x / base;
  let frac = (x % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return (neg ? "-" : "") + group(int) + (frac ? "." + frac : "");
}

/// Exact parse of "1.5e18", "1000", "0x10", "1_000": a BigInt, or throws.
export function parseInt256(text) {
  const s = text.trim().replace(/[_,\s]/g, "");
  if (!s) throw new Error("enter a number");
  if (/^-?0x[0-9a-f]+$/i.test(s)) {
    const neg = s.startsWith("-");
    const v = BigInt(neg ? s.slice(1) : s);
    return neg ? -v : v;
  }
  const m = s.match(/^(-?)(\d*)(?:\.(\d*))?(?:e(\d+))?$/i);
  if (!m || (!m[2] && !m[3])) throw new Error("not a number");
  const [, sign, int, frac = "", exp = "0"] = m;
  const e = Number(exp);
  if (e > 200) throw new Error("exponent too large");
  if (/[1-9]/.test(frac.slice(e))) throw new Error("not a whole number");
  const v = BigInt((int || "0") + frac.padEnd(e, "0").slice(0, e));
  return sign ? -v : v;
}

export function relTime(sec) {
  const d = Math.max(0, Date.now() / 1000 - sec);
  if (d < 60) return `${Math.floor(d)}s ago`;
  if (d < 3600) return `${Math.floor(d / 60)} min ago`;
  if (d < 86400) return `${Math.floor(d / 3600)} h ago`;
  return `${Math.floor(d / 86400)} d ago`;
}

export function evmAddr(v) {
  return checksum(v);
}
