// Uniswap v4 app: Explore (pools and transactions) and the pool page. Every
// figure comes from the chain: pooled tokens from ModifyLiquidity logs at the
// current price, 24 h volume and fees from Swap logs since the first block of
// the last 24 hours (found by block timestamps), price and liquidity from
// StateView. There is no USD price feed, so values stay in token units.

import * as V4 from "./v4.js";
import { feeLabel } from "./uniswap-data.js";
import { h, short, errText, fmtAmt, fmtNum, fmtL, pairIcons, pairName, loading, errorBox, emptyBox } from "./uniswap-ui.js";
import { copyBtn, addrView } from "./common.js";
import { relTime } from "../ui.js";

const priceOf = (pl, sqrtP = pl.sqrtP) => V4.price(sqrtP, pl.t0.decimals, pl.t1.decimals);

function amountPair(pl, a0, a1) {
  return h("span", { class: "uni-amts" }, `${fmtAmt(a0, pl.t0)} ${pl.t0.label}`, h("br"), `${fmtAmt(a1, pl.t1)} ${pl.t1.label}`);
}

/// TVL in token1 units: pooled token1 plus pooled token0 at the current price.
function tvlIn1(pl) {
  const s = pl.stats;
  if (!s || s.pooled0 === null) return null;
  return Number(s.pooled1) / 10 ** pl.t1.decimals + (Number(s.pooled0) / 10 ** pl.t0.decimals) * priceOf(pl);
}

function feeChip(pl) {
  return h("span", { class: "uni-chiptag" }, feeLabel(pl.key.fee));
}

function cell(label, ...kids) {
  return h("td", { "data-label": label }, ...kids);
}

function subtabs(cur) {
  const t = (href, text, key) => h("a", { href, "aria-current": cur === key ? "page" : null }, text);
  return h("nav", { class: "uni-subtabs", "aria-label": "Explore" }, t("#/explore", "Pools", "pools"), t("#/explore/transactions", "Transactions", "txs"));
}

export function exploreView(ctx, box, sub) {
  const { store } = ctx;
  const stats = h("div", { class: "uni-stats" });
  const body = h("div", null, loading("Reading pools from Initialize logs…"));
  box.replaceChildren(h("div", { class: "uni-head" }, h("h2", null, "Explore"), h("span", { class: "grow" }),
    h("a", { class: "btn sm", href: "#/positions/new" }, "Create a pool or position")), stats, subtabs(sub === "transactions" ? "txs" : "pools"), body);

  const load = async () => {
    let pools;
    try {
      pools = await store.loadPools();
    } catch (e) {
      body.replaceChildren(errorBox(`Could not read pools: ${errText(e)}`, load));
      return;
    }
    const stat = (k, v) => h("div", null, h("div", { class: "k" }, k), h("div", { class: "v" }, v));
    stats.replaceChildren(stat("Pools", String(pools.size)), stat("Swaps, last 24 h", "…"), stat("Swaps, all time", "…"));
    if (sub !== "transactions") renderPools(pools, false);
    let ev;
    try {
      ev = await store.loadEvents();
    } catch (e) {
      body.append(errorBox(`Could not read Swap and ModifyLiquidity logs: ${errText(e)}`, load));
      return;
    }
    const all = [...pools.values()];
    stats.replaceChildren(stat("Pools", String(pools.size)),
      stat("Swaps, last 24 h", String(all.reduce((n, pl) => n + (pl.stats ? pl.stats.n24 : 0), 0))),
      stat("Swaps, all time", String(all.reduce((n, pl) => n + (pl.stats ? pl.stats.swaps.length : 0), 0))));
    if (sub === "transactions") body.replaceChildren(txTable(ctx, ev.events.slice(0, 50), true));
    else renderPools(pools, true);
  };

  const renderPools = (pools, withStats) => {
    if (!pools.size) {
      body.replaceChildren(emptyBox("No pools yet", "PoolManager.initialize has not been called on this deployment.", h("a", { class: "btn primary sm", href: "#/positions/new" }, "Create a pool")));
      return;
    }
    const list = [...pools.values()].sort((a, b) => (tvlIn1(b) ?? -1) - (tvlIn1(a) ?? -1) || Number((b.liquidity ?? 0n) - (a.liquidity ?? 0n)));
    const wait = () => h("span", { class: "faint" }, "…");
    body.replaceChildren(h("div", { class: "table rtable uni-table" }, h("table", null,
      h("thead", null, h("tr", null, ["#", "Pool", "Pooled tokens", "Price", "Volume, 24 h", "Fees, 24 h", "Swaps, 24 h"].map((t) => h("th", { scope: "col" }, t)))),
      h("tbody", null, list.map((pl, i) => {
        const s = pl.stats;
        const tr = h("tr", { class: "clk", "data-pool": pl.id, onclick: (e) => { if (!e.target.closest("a,button")) location.hash = `#/pool/${pl.id}`; } },
          cell("#", String(i + 1)),
          h("td", { class: "cname" }, h("a", { class: "uni-cell", href: `#/pool/${pl.id}` }, pairIcons(pl.t0, pl.t1, true), pairName(pl)), " ", feeChip(pl),
            pl.key.hooks !== V4.ZERO ? h("span", { class: "uni-tag", title: pl.key.hooks }, "hooks") : null),
          cell("Pooled tokens", withStats && s ? amountPair(pl, s.pooled0, s.pooled1) : wait()),
          cell("Price", h("span", { class: "uni-amts num" }, `${fmtNum(priceOf(pl))} ${pl.t1.label}`, h("br"), h("span", { class: "faint sm" }, `per ${pl.t0.label}`))),
          cell("Volume, 24 h", withStats && s ? amountPair(pl, s.vol0, s.vol1) : wait()),
          cell("Fees, 24 h", withStats && s ? amountPair(pl, s.fees0, s.fees1) : wait()),
          cell("Swaps, 24 h", withStats && s ? h("span", { class: "num" }, String(s.n24)) : wait()));
        return tr;
      })))),
    h("p", { class: "faint sm" }, "Pooled tokens: the liquidity of every range (ModifyLiquidity logs) at the current price, fees owed to positions not included. Volume: the amounts paid into the pool by Swap logs since the first block of the last 24 hours; fees at the swap's LP fee. Price and liquidity: StateView."));
  };
  load();
}

// ---------------------------------------------------------------- transactions

function describe(e) {
  const pl = e.pool;
  if (e.kind === "swap") {
    const { amount0, amount1 } = e.swap;
    const [paidT, paid, gotT, got] = amount0 < 0n ? [pl.t0, -amount0, pl.t1, amount1] : [pl.t1, -amount1, pl.t0, amount0];
    return { type: "Swap", text: `${fmtAmt(paid, paidT)} ${paidT.label} for ${fmtAmt(got, gotT)} ${gotT.label}` };
  }
  const a = e.log.args;
  const lo = V4.priceAtTick(Number(a.tickLower), pl.t0.decimals, pl.t1.decimals), hi = V4.priceAtTick(Number(a.tickUpper), pl.t0.decimals, pl.t1.decimals);
  const full = Number(a.tickLower) <= V4.minUsableTick(pl.key.tickSpacing) && Number(a.tickUpper) >= V4.maxUsableTick(pl.key.tickSpacing);
  const L = a.liquidityDelta < 0n ? -a.liquidityDelta : a.liquidityDelta;
  return { type: e.kind === "add" ? "Add" : "Remove", text: `liquidity ${L.toLocaleString("en-US")}, range ${full ? "full" : `${fmtNum(lo)} to ${fmtNum(hi)} ${pl.t1.label}/${pl.t0.label}`}` };
}

export function txTable(ctx, events, withPool) {
  if (!events.length) return emptyBox("No transactions yet", "No Swap or ModifyLiquidity logs on this PoolManager.");
  const exp = ctx.env.net.explorer;
  const rows = events.map((e) => {
    const d = describe(e);
    const when = h("span", { class: "faint" }, `block ${e.block.toLocaleString("en-US")}`);
    ctx.store.blockTime(e.block).then((ts) => { if (ts) { when.textContent = relTime(ts); when.title = `block ${e.block}, ${new Date(ts * 1000).toISOString()}`; } }, () => {});
    return h("tr", null,
      cell("Time", when),
      cell("Type", h("b", null, d.type)),
      withPool ? cell("Pool", h("a", { href: `#/pool/${e.pool.id}` }, pairName(e.pool)), " ", feeChip(e.pool)) : null,
      h("td", { class: "uni-wrap", "data-label": "Details" }, d.text),
      cell("Transaction", exp ? h("a", { class: "mono", href: `${exp}/tx/${e.tx}`, target: "_blank", rel: "noopener" }, short(e.tx)) : h("span", { class: "mono" }, short(e.tx))));
  });
  return h("div", { class: "table rtable uni-table" }, h("table", null,
    h("thead", null, h("tr", null, ["Time", "Type", withPool ? "Pool" : null, "Details", "Transaction"].filter(Boolean).map((t) => h("th", { scope: "col" }, t)))),
    h("tbody", null, rows)));
}

// ---------------------------------------------------------------- pool page

export function poolView(ctx, box, id) {
  const { store } = ctx;
  box.replaceChildren(loading("Reading the pool…"));
  const load = async () => {
    let pools;
    try {
      pools = await store.loadPools();
    } catch (e) {
      box.replaceChildren(errorBox(`Could not read pools: ${errText(e)}`, load));
      return;
    }
    const pl = [...pools.values()].find((p) => p.id.toLowerCase() === String(id).toLowerCase());
    if (!pl) {
      box.replaceChildren(emptyBox("Pool not found", `No Initialize log for pool id ${short(String(id))} on this PoolManager.`, h("a", { class: "btn sm", href: "#/explore" }, "All pools")));
      return;
    }
    let inverted = false;
    const priceLine = h("div", { class: "uni-inline" });
    const renderPrice = () => {
      const p = priceOf(pl);
      priceLine.replaceChildren(h("b", { class: "num" }, inverted ? `1 ${pl.t1.label} = ${fmtNum(1 / p)} ${pl.t0.label}` : `1 ${pl.t0.label} = ${fmtNum(p)} ${pl.t1.label}`),
        h("button", { type: "button", class: "lnk", onclick: () => { inverted = !inverted; renderPrice(); } }, "Invert"));
    };
    renderPrice();
    const statsBox = h("div", { class: "uni-stats" });
    const chartBox = h("div", { class: "uni-chart" }, loading("Reading Swap logs…"));
    const txBox = h("div", null, loading("Reading transactions…"));
    box.replaceChildren(
      h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/explore" }, "Explore"), " / ", h("a", { href: "#/explore" }, "Pools"), " / ", pairName(pl)),
      h("div", { class: "uni-head", style: "margin-top:10px" }, pairIcons(pl.t0, pl.t1), h("h2", null, pairName(pl)), feeChip(pl),
        pl.key.hooks !== V4.ZERO ? h("span", { class: "uni-tag" }, "hooks") : null, h("span", { class: "grow" }),
        h("a", { class: "btn sm", href: `#/swap?in=${pl.key.currency0}&out=${pl.key.currency1}` }, "Swap"),
        h("a", { class: "btn primary sm", href: `#/positions/new?pool=${pl.id}` }, "Add liquidity")),
      priceLine,
      h("div", { class: "uni-grid", style: "margin-top:16px" },
        h("div", null, h("div", { class: "uni-panel" }, h("h3", null, `Price, ${pl.t1.label} per ${pl.t0.label}`), chartBox)),
        h("div", null, h("div", { class: "uni-panel" }, h("h3", null, "Stats"), statsBox),
          h("div", { class: "uni-panel" }, h("h3", null, "Pool"), h("dl", { class: "uni-dl" },
            h("dt", null, "Pool id"), h("dd", null, h("span", { class: "mono", title: pl.id }, short(pl.id)), copyBtn(pl.id, "pool id")),
            h("dt", null, pl.t0.label), h("dd", null, pl.t0.native ? "native value" : addrView(ctx.env, pl.t0.address, `${pl.t0.label} address`)),
            h("dt", null, pl.t1.label), h("dd", null, addrView(ctx.env, pl.t1.address, `${pl.t1.label} address`)),
            h("dt", null, "Tick spacing"), h("dd", null, String(pl.key.tickSpacing)),
            h("dt", null, "Hooks"), h("dd", null, pl.key.hooks === V4.ZERO ? "none" : addrView(ctx.env, pl.key.hooks, "hooks address")),
            h("dt", null, "Created"), h("dd", null, `block ${pl.createdBlock.toLocaleString("en-US")}`))))),
      h("section", { class: "uni-sec" }, h("h3", null, "Transactions"), txBox));
    const stat = (k, v, small) => h("div", null, h("div", { class: "k" }, k), h("div", { class: "v" }, v, small ? h("small", null, small) : null));
    const renderStats = () => {
      const s = pl.stats;
      const tvl = tvlIn1(pl);
      statsBox.replaceChildren(
        stat("Pool balances", s ? `${fmtAmt(s.pooled0, pl.t0)} ${pl.t0.label}` : "…", s ? `${fmtAmt(s.pooled1, pl.t1)} ${pl.t1.label}` : null),
        stat(`TVL in ${pl.t1.label}`, tvl === null ? "…" : fmtNum(tvl)),
        stat("Volume, 24 h", s ? `${fmtAmt(s.vol0, pl.t0)} ${pl.t0.label}` : "…", s ? `${fmtAmt(s.vol1, pl.t1)} ${pl.t1.label}` : null),
        stat("Fees, 24 h", s ? `${fmtAmt(s.fees0, pl.t0)} ${pl.t0.label}` : "…", s ? `${fmtAmt(s.fees1, pl.t1)} ${pl.t1.label}` : null),
        stat("Swaps, 24 h", s ? String(s.n24) : "…"),
        stat("Active liquidity", pl.liquidity === null ? "-" : fmtL(pl.liquidity), `tick ${pl.tick}`));
    };
    renderStats();
    try {
      const ev = await store.loadEvents();
      renderStats();
      chartBox.replaceChildren(priceChart(ctx, pl));
      txBox.replaceChildren(txTable(ctx, ev.events.filter((e) => e.pool.id === pl.id).slice(0, 25), false));
    } catch (e) {
      chartBox.replaceChildren(errorBox(`Could not read logs: ${errText(e)}`, load));
      txBox.replaceChildren();
    }
  };
  load();
}

// ---------------------------------------------------------------- chart

/// An axis label with enough significant digits that labels `span` apart differ.
function axisNum(v, span) {
  if (!(span > 0) || !(Math.abs(v) > 0)) return fmtNum(v);
  const digits = Math.min(12, Math.max(3, Math.ceil(Math.log10(Math.abs(v) / span)) + 2));
  return Number(v.toPrecision(digits)).toLocaleString("en-US", { maximumSignificantDigits: digits });
}

const SVGNS = "http://www.w3.org/2000/svg";
const s = (tag, attrs, ...kids) => {
  const el = document.createElementNS(SVGNS, tag);
  for (const [k, v] of Object.entries(attrs || {})) el.setAttribute(k, v);
  for (const k of kids) el.append(k);
  return el;
};

/// Price after each swap (the Swap log's sqrtPriceX96), from the pool's initial price. One series: no legend.
function priceChart(ctx, pl) {
  const pts = [{ block: pl.createdBlock, p: priceOf(pl, pl.initSqrtP), what: "initialized" }];
  for (const sw of [...pl.stats.swaps].sort((a, b) => a.block - b.block)) pts.push({ block: sw.block, p: priceOf(pl, sw.sqrtP), what: "after swap" });
  const data = pts.filter((x) => x.p !== null && isFinite(x.p));
  if (data.length < 2) return h("p", { class: "uni-loading" }, "No swaps yet: the chart starts with the first swap.");
  const W = 600, H = 200, L = 56, R = 10, T = 10, B = 24;
  const xs = data.map((d) => d.block), ys = data.map((d) => d.p);
  let [x0, x1] = [Math.min(...xs), Math.max(...xs)];
  if (x0 === x1) x1 = x0 + 1;
  let [y0, y1] = [Math.min(...ys), Math.max(...ys)];
  if (y0 === y1) { y0 *= 0.99; y1 *= 1.01; }
  const pad = (y1 - y0) * 0.08;
  y0 -= pad; y1 += pad;
  const X = (b) => L + ((b - x0) / (x1 - x0)) * (W - L - R);
  const Y = (p) => T + (1 - (p - y0) / (y1 - y0)) * (H - T - B);
  const svg = s("svg", { viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": `Price of ${pl.t0.label} in ${pl.t1.label} after each of ${data.length - 1} swaps, from ${fmtNum(data[0].p)} to ${fmtNum(data.at(-1).p)}` });
  for (let i = 0; i <= 2; i++) {
    const v = y0 + ((y1 - y0) * i) / 2;
    svg.append(s("line", { class: "grid", x1: L, x2: W - R, y1: Y(v), y2: Y(v) }), s("text", { class: "ax", x: L - 6, y: Y(v) + 4, "text-anchor": "end" }, axisNum(v, y1 - y0)));
  }
  svg.append(s("text", { class: "ax", x: L, y: H - 6 }, `block ${x0.toLocaleString("en-US")}`), s("text", { class: "ax", x: W - R, y: H - 6, "text-anchor": "end" }, `block ${x1.toLocaleString("en-US")}`));
  // Step line: the price holds until the next swap.
  let d = `M${X(data[0].block)},${Y(data[0].p)}`;
  for (let i = 1; i < data.length; i++) d += ` H${X(data[i].block)} V${Y(data[i].p)}`;
  svg.append(s("path", { class: "ln", d }));
  const hair = s("line", { class: "hair", y1: T, y2: H - B, visibility: "hidden" });
  const dot = s("circle", { class: "dot", r: 4, visibility: "hidden" });
  const hit = s("rect", { x: L, y: 0, width: W - L - R, height: H, fill: "transparent" });
  svg.append(hair, dot, hit);
  const tip = h("div", { class: "uni-tip", hidden: true });
  const wrap = h("div", { class: "uni-chart" }, svg, tip);
  hit.addEventListener("pointermove", (ev) => {
    const r = svg.getBoundingClientRect();
    const bx = x0 + (((ev.clientX - r.left) / r.width) * W - L) / (W - L - R) * (x1 - x0);
    let best = data[0];
    for (const q of data) if (q.block <= bx) best = q;
    const cx = X(best.block), cy = Y(best.p);
    for (const [el, k, v] of [[hair, "x1", cx], [hair, "x2", cx], [dot, "cx", cx], [dot, "cy", cy]]) el.setAttribute(k, v);
    hair.setAttribute("visibility", "visible");
    dot.setAttribute("visibility", "visible");
    tip.hidden = false;
    tip.style.left = `${(cx / W) * r.width}px`;
    tip.style.top = `${(cy / H) * r.height}px`;
    tip.textContent = `${fmtNum(best.p)} ${pl.t1.label}, block ${best.block.toLocaleString("en-US")} (${best.what})`;
  });
  hit.addEventListener("pointerleave", () => { hair.setAttribute("visibility", "hidden"); dot.setAttribute("visibility", "hidden"); tip.hidden = true; });
  const table = h("details", { class: "rawd", style: "margin-top:8px" }, h("summary", null, "Data"),
    h("div", { class: "table uni-table", style: "margin-top:6px;max-height:220px;overflow:auto" }, h("table", null,
      h("thead", null, h("tr", null, h("th", null, "Block"), h("th", null, `Price (${pl.t1.label})`), h("th", null, "Point"))),
      h("tbody", null, data.map((q) => h("tr", null, h("td", { class: "num" }, q.block.toLocaleString("en-US")), h("td", { class: "num" }, fmtNum(q.p)), h("td", null, q.what)))))));
  return h("div", null, wrap, table);
}
