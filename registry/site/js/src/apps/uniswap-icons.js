// Token marks and small icons of the Uniswap and Morpho apps, drawn here
// (no artwork from the original interfaces or token issuers):
//   STRK: an indigo disc with a folded triangle (a nod to STARK proofs);
//   tUSD: a green disc with a dollar sign; a vault share of tUSD (hdtUSD)
//   gets the tUSD disc with a ring; any other token a disc in a hue taken
//   from its address, with its first letter.
// TODO(common.js): agent A adds shared STRK/tUSD icons and a logo fallback
// there; switch to them once they land.

import { h } from "./common.js";

const esc = (s) => String(s).replace(/[^A-Za-z0-9]/g, "");

const STRK = `<svg viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="16" fill="#25228c"/><circle cx="16" cy="16" r="15.5" fill="none" stroke="#ffffff" stroke-opacity=".12"/>`
  + `<path d="M16 7.5 25 23H7z" fill="none" stroke="#ffffff" stroke-width="2" stroke-linejoin="round"/><path d="M11.5 15.25h9L16 23z" fill="#ffb49a"/></svg>`;
const TUSD = (ring) => `<svg viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="16" fill="#0b7a5a"/>`
  + (ring ? `<circle cx="16" cy="16" r="13" fill="none" stroke="#ffffff" stroke-opacity=".55" stroke-width="1.4" stroke-dasharray="2.2 2.2"/>` : "")
  + `<path d="M19.6 11.6c-.7-1-2-1.6-3.6-1.6-2.1 0-3.6 1.1-3.6 2.8 0 3.9 7.4 2.2 7.4 6.2 0 1.8-1.6 3-3.8 3-1.7 0-3.1-.7-3.8-1.9M16 7.6v2.4M16 22v2.4" fill="none" stroke="#ffffff" stroke-width="2.1" stroke-linecap="round"/></svg>`;

function hue(seed) {
  let x = 0;
  for (const c of String(seed || "")) x = (x * 31 + c.charCodeAt(0)) >>> 0;
  return x % 360;
}

/// The mark of a token { symbol, address }: an inline SVG in a span of class `tico`.
export function tokenMark(t, size = 24, cls = "") {
  const s = (t && (t.symbol || t.label)) || "?";
  const base = s.replace(/\s*\(ERC20\)$/, "");
  let svg;
  if (base === "STRK") svg = STRK;
  else if (base === "tUSD") svg = TUSD(false);
  else if (/tUSD$/.test(base)) svg = TUSD(true);
  else {
    const hh = hue((t && t.address) || s);
    const letter = (esc(base)[0] || "?").toUpperCase();
    svg = `<svg viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="16" fill="hsl(${hh} 55% 42%)"/>`
      + `<text x="16" y="21" text-anchor="middle" font-family="ui-sans-serif,-apple-system,Segoe UI,Roboto,sans-serif" font-size="14" font-weight="700" fill="#fff">${letter}</text></svg>`;
  }
  return h("span", { class: `tico${cls ? " " + cls : ""}`, style: `width:${size}px;height:${size}px`, "aria-hidden": "true", html: svg });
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
.tico { display: inline-block; flex: 0 0 auto; border-radius: 50%; line-height: 0; vertical-align: middle; }
.tico svg { width: 100%; height: 100%; display: block; }
.tpair { display: inline-flex; align-items: center; flex: 0 0 auto; }
.tpair .tico + .tico { margin-left: calc(var(--s) * -0.32); box-shadow: 0 0 0 2px var(--surface); }
.ic { display: inline-flex; line-height: 0; }
`;

export function addIconCss() {
  if (!document.getElementById("hd-ico-css")) document.head.append(h("style", { id: "hd-ico-css" }, ICON_CSS));
}
