// Token marks and small icons of the Uniswap and Morpho apps. The marks
// are the shared tokenIcon of ds.js (STRK, tUSD, a ringed tUSD for vault
// shares, a letter disc for anything else), so every app draws a token the
// same way.

import { h, tokenIcon } from "./common.js";

/// The mark of a token { symbol, address }: the shared tokenIcon, with class `tico`.
export function tokenMark(t, size = 24, cls = "") {
  const s = (t && (t.symbol || t.label)) || "?";
  const el = tokenIcon(s.replace(/\s*\(ERC20\)$/, ""), size);
  el.classList.add("tico");
  if (cls) el.classList.add(...cls.split(/\s+/).filter(Boolean));
  return el;
}

/// Two marks overlapping, as a pair's.
export function pairMarks(a, b, size = 24) {
  return h("span", { class: "tpair", style: `--s:${size}px` }, tokenMark(a, size), tokenMark(b, size));
}

export const CHEVRON = `<svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true"><path d="M3 4.5 6 7.5 9 4.5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>`;
export const CLOSE = `<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true"><path d="M4 4l8 8M12 4l-8 8" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round"/></svg>`;
export const ARROW_DOWN = `<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true"><path d="M8 3v10M4 9l4 4 4-4" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"/></svg>`;
export const GEAR = `<svg viewBox="0 0 16 16" width="15" height="15" aria-hidden="true"><path d="M8 5.5a2.5 2.5 0 1 0 0 5 2.5 2.5 0 0 0 0-5Z" fill="none" stroke="currentColor" stroke-width="1.4"/><path d="M8 1.5v1.6M8 12.9v1.6M1.5 8h1.6M12.9 8h1.6M3.4 3.4l1.1 1.1M11.5 11.5l1.1 1.1M3.4 12.6l1.1-1.1M11.5 4.5l1.1-1.1" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round"/></svg>`;
export const CHECK = `<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true"><path d="M3.5 8.5 6.5 11.5 12.5 5" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/></svg>`;

export const icon = (svg, cls = "ic") => h("span", { class: cls, "aria-hidden": "true", html: svg });

/// Shared CSS of the marks (both apps add it once).
export const ICON_CSS = `
.tpair { display: inline-flex; align-items: center; flex: 0 0 auto; }
.tpair .tico + .tico { margin-left: calc(var(--s) * -0.32); box-shadow: 0 0 0 2px var(--surface); }
.ic { display: inline-flex; line-height: 0; }
`;

export function addIconCss() {
  if (!document.getElementById("hd-ico-css")) document.head.append(h("style", { id: "hd-ico-css" }, ICON_CSS));
}
