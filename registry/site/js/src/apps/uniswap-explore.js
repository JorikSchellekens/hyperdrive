// Uniswap v4 app: Explore (pools and transactions) and the pool page. Every
// figure comes from the chain: pooled tokens from ModifyLiquidity logs at the
// current price, 24 h volume and fees from Swap logs since the first block of
// the last 24 hours (found by block timestamps), price and liquidity from
// StateView. There is no USD price feed: values are in the pool's quote token
// (test USD when the pool has it, else token1), converted at the pool's price
// (TVL) or at each swap's own rate (volume, fees). Raw protocol values (ticks,
// liquidity units, sqrtPriceX96) sit under a Details disclosure.

import * as V4 from "./v4.js";
import { feeLabel, quoteSide, quotePrice, valueQ } from "./uniswap-data.js";
import { h, short, errText, fmtAmt, fmtNum, fmtL, fmtQ, pairIcons, pairName, tokAmt, rawDetails, errorBox, emptyBox, skeleton } from "./uniswap-ui.js";
import { copyBtn, addrView, stackTable } from "./common.js";
import { relTime } from "../ui.js";

const priceOf = (pl, sqrtP = pl.sqrtP) => V4.price(sqrtP, pl.t0.decimals, pl.t1.decimals);
const qTok = (pl) => (quoteSide(pl) === 1 ? pl.t1 : pl.t0);
const oTok = (pl) => (quoteSide(pl) === 1 ? pl.t0 : pl.t1);

/// TVL in the quote token: both pooled amounts at the current price.
function tvlQ(pl) {
  const s = pl.stats;
  if (!s || s.pooled0 === null) return null;
  return valueQ(pl, s.pooled0, s.pooled1);
}

/// Fee APR from the last 24 hours: fees x 365 / TVL (null without both).
function aprOf(pl) {
  const tvl = tvlQ(pl);
  if (!pl.stats || !(tvl > 0)) return null;
  return (pl.stats.feesQ * 365) / tvl;
}

function feeChip(pl) {
  return h("span", { class: "uni-chiptag" }, feeLabel(pl.key.fee));
}

function cell(label, ...kids) {
  return h("td", { "data-label": label }, ...kids);
}

/// "1 STRK = 0.25 tUSD" in the pool's natural direction (quote per other).
function priceLine(pl) {
  return `1 ${oTok(pl).label} = ${fmtNum(quotePrice(pl))} ${qTok(pl).label}`;
}

function subtabs(cur) {
  const t = (href, text, key) => h("a", { href, "aria-current": cur === key ? "page" : null }, text);
  return h("nav", { class: "uni-subtabs", "aria-label": "Explore" }, t("#/explore", "Pools", "pools"), t("#/explore/transactions", "Transactions", "txs"));
}

export function exploreView(ctx, box, sub) {
  const { store } = ctx;
  const stats = h("div", { class: "uni-stats uni-stats-top" });
  const body = h("div", null, skeleton(3, "Reading pools"));
  box.replaceChildren(h("div", { class: "uni-head" }, h("h2", null, "Explore"), h("span", { class: "grow" }),
    h("a", { class: "btn primary sm", href: "#/positions/new" }, "New position")), stats, subtabs(sub === "transactions" ? "txs" : "pools"), body);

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
    const list = [...pools.values()].sort((a, b) => (tvlQ(b) ?? -1) - (tvlQ(a) ?? -1) || Number((b.liquidity ?? 0n) - (a.liquidity ?? 0n)));
    const wait = () => h("span", { class: "uni-skline", "aria-label": "loading" });
    body.replaceChildren(stackTable(h("div", { class: "table rtable uni-table uni-pools" }, h("table", null,
      h("thead", null, h("tr", null, ["#", "Pool", "TVL", "Price", "Volume, 24 h", "Fees, 24 h", "Fee APR"].map((t, i) => h("th", { scope: "col", class: i >= 2 ? "num" : null }, t)))),
      h("tbody", null, list.map((pl, i) => {
        const s = pl.stats;
        const q = qTok(pl);
        const apr = aprOf(pl);
        return h("tr", { class: "clk", "data-pool": pl.id, onclick: (e) => { if (!e.target.closest("a,button")) location.hash = `#/pool/${pl.id}`; } },
          cell("#", h("span", { class: "faint" }, String(i + 1))),
          h("td", { class: "cname" }, h("div", { class: "uni-cell" }, h("a", { class: "uni-cell", href: `#/pool/${pl.id}` }, pairIcons(pl.t0, pl.t1, 22), h("b", null, pairName(pl))), feeChip(pl),
            pl.key.hooks !== V4.ZERO ? h("span", { class: "uni-tag", title: pl.key.hooks }, "hooks") : null)),
          h("td", { class: "num", "data-label": "TVL", title: s && s.pooled0 !== null ? `${fmtAmt(s.pooled0, pl.t0)} ${pl.t0.label} + ${fmtAmt(s.pooled1, pl.t1)} ${pl.t1.label}` : null },
            withStats && s ? h("span", { "data-k": "tvl" }, fmtQ(tvlQ(pl), q)) : wait()),
          h("td", { class: "num", "data-label": "Price" }, h("span", { "data-k": "price" }, priceLine(pl))),
          h("td", { class: "num", "data-label": "Volume, 24 h" }, withStats && s ? h("span", { "data-k": "vol" }, fmtQ(s.volQ, q)) : wait()),
          h("td", { class: "num", "data-label": "Fees, 24 h" }, withStats && s ? h("span", { "data-k": "fees" }, fmtQ(s.feesQ, q)) : wait()),
          h("td", { class: "num", "data-label": "Fee APR" }, withStats && s ? (apr === null ? h("span", { class: "faint" }, "-") : `${(apr * 100).toFixed(2)}%`) : wait()));
      })))), { 0: "lo lo-md", 1: "pri", 5: "lo-md" }),
    h("p", { class: "faint sm uni-foot" }, "Values in the pool's test USD side. TVL: every range's liquidity (ModifyLiquidity logs) at the current price, fees owed not included. Volume: the test USD leg of each swap since the first block of the last 24 hours (Swap logs); fees at the swap's LP fee and rate. Fee APR: 24 h fees x 365 / TVL."));
  };
  load();
}

// ---------------------------------------------------------------- transactions

function describe(e) {
  const pl = e.pool;
  if (e.kind === "swap") {
    const { amount0, amount1 } = e.swap;
    const [paidT, paid, gotT, got] = amount0 < 0n ? [pl.t0, -amount0, pl.t1, amount1] : [pl.t1, -amount1, pl.t0, amount0];
    const q = quoteSide(pl);
    const qv = Number(q === 0 ? (amount0 < 0n ? -amount0 : amount0) : (amount1 < 0n ? -amount1 : amount1)) / 10 ** qTok(pl).decimals;
    return { type: `Swap ${paidT.label}`, verb: "for", a: [paid, paidT], b: [got, gotT], value: qv, title: `${fmtAmt(paid, paidT)} ${paidT.label} for ${fmtAmt(got, gotT)} ${gotT.label}` };
  }
  const a = e.log.args;
  const full = Number(a.tickLower) <= V4.minUsableTick(pl.key.tickSpacing) && Number(a.tickUpper) >= V4.maxUsableTick(pl.key.tickSpacing);
  const lo = V4.priceAtTick(Number(a.tickLower), pl.t0.decimals, pl.t1.decimals), hi = V4.priceAtTick(Number(a.tickUpper), pl.t0.decimals, pl.t1.decimals);
  const L = a.liquidityDelta < 0n ? -a.liquidityDelta : a.liquidityDelta;
  const q = quoteSide(pl);
  const x0 = Number(e.amount0) / 10 ** pl.t0.decimals, x1 = Number(e.amount1) / 10 ** pl.t1.decimals;
  // Valued at the pool's current price (the amounts are those of the time).
  const p = quotePrice(pl);
  const value = pl.sqrtP === null ? null : q === 1 ? x1 + x0 * p : x0 + x1 * p;
  return {
    type: e.kind === "add" ? "Add" : "Remove", verb: "and", a: [e.amount0, pl.t0], b: [e.amount1, pl.t1], value,
    range: full ? "Full range" : `${fmtNum(lo)} to ${fmtNum(hi)} ${pl.t1.label} per ${pl.t0.label}`,
    raw: `liquidity ${L.toLocaleString("en-US")}, ticks ${a.tickLower} to ${a.tickUpper}`,
  };
}

export function txTable(ctx, events, withPool) {
  if (!events.length) return emptyBox("No transactions yet", "Swaps and liquidity changes appear here.", h("a", { class: "btn primary sm", href: "#/swap" }, "Swap"));
  const exp = ctx.env.net.explorer;
  const rows = events.map((e) => {
    const d = describe(e);
    const when = h("span", { class: "faint" }, `block ${e.block.toLocaleString("en-US")}`);
    ctx.store.blockTime(e.block).then((ts) => { if (ts) { when.textContent = relTime(ts); when.title = `block ${e.block}, ${new Date(ts * 1000).toISOString()}`; } }, () => {});
    return h("tr", null,
      cell("Time", when),
      cell("Type", h("b", null, d.type)),
      withPool ? cell("Pool", h("a", { class: "uni-cell", href: `#/pool/${e.pool.id}` }, pairIcons(e.pool.t0, e.pool.t1, 18), pairName(e.pool)), " ", feeChip(e.pool)) : null,
      h("td", { class: "num", "data-label": `Value (${qTok(e.pool).label})` }, d.value === null ? "-" : fmtQ(d.value, qTok(e.pool))),
      h("td", { class: "uni-wrap", "data-label": "Amounts" }, h("span", { class: "uni-txamts", title: d.title || d.raw || null },
        tokAmt(d.a[0], d.a[1]), h("span", { class: "faint" }, ` ${d.verb} `), tokAmt(d.b[0], d.b[1])),
      d.range ? h("div", { class: "faint sm", title: d.raw }, d.range) : null),
      cell("Transaction", exp ? h("a", { class: "mono", href: `${exp}/tx/${e.tx}`, target: "_blank", rel: "noopener" }, short(e.tx)) : h("span", { class: "mono" }, short(e.tx))));
  });
  const roles = withPool ? { 0: "tag", 1: "pri", 2: "wide", 4: "wide", 5: "lo" } : { 0: "tag", 1: "pri", 3: "wide", 4: "lo" };
  return stackTable(h("div", { class: "table rtable uni-table uni-txs" }, h("table", null,
    h("thead", null, h("tr", null, ["Time", "Type", withPool ? "Pool" : null, "Value", "Amounts", "Transaction"].filter(Boolean).map((t) => h("th", { scope: "col", class: t === "Value" ? "num" : null }, t)))),
    h("tbody", null, rows))), roles);
}

// ---------------------------------------------------------------- pool page

export function poolView(ctx, box, id) {
  const { store } = ctx;
  box.replaceChildren(skeleton(4, "Reading the pool"));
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
    const q = qTok(pl), o = oTok(pl);
    let inverted = false;
    const priceEl = h("div", { class: "uni-inline uni-price" });
    const renderPrice = () => {
      const p = quotePrice(pl);
      priceEl.replaceChildren(h("b", { class: "num" }, inverted ? `1 ${q.label} = ${fmtNum(1 / p)} ${o.label}` : `1 ${o.label} = ${fmtNum(p)} ${q.label}`),
        h("button", { type: "button", class: "lnk", onclick: () => { inverted = !inverted; renderPrice(); } }, "Invert"));
    };
    renderPrice();
    const statsBox = h("div", { class: "uni-stats" });
    const chartBox = h("div", { class: "uni-chart" }, skeleton(1, "Reading Swap logs"));
    const txBox = h("div", null, skeleton(3, "Reading transactions"));
    box.replaceChildren(
      h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/explore" }, "Explore"), " / ", h("a", { href: "#/explore" }, "Pools"), " / ", pairName(pl)),
      h("div", { class: "uni-head", style: "margin-top:10px" }, pairIcons(pl.t0, pl.t1, 32), h("h2", null, pairName(pl)), feeChip(pl),
        pl.key.hooks !== V4.ZERO ? h("span", { class: "uni-tag" }, "hooks") : null, h("span", { class: "grow" }),
        h("a", { class: "btn sm", href: `#/swap?in=${pl.key.currency0}&out=${pl.key.currency1}` }, "Swap"),
        h("a", { class: "btn primary sm", href: `#/positions/new?pool=${pl.id}` }, "Add liquidity")),
      priceEl,
      h("div", { class: "uni-grid", style: "margin-top:16px" },
        h("div", null, h("div", { class: "uni-panel" }, h("h3", null, `Price, ${q.label} per ${o.label}`), chartBox)),
        h("div", null, h("div", { class: "uni-panel" }, h("h3", null, "Stats"), statsBox),
          h("div", { class: "uni-panel" }, h("h3", null, "Pool"), h("dl", { class: "uni-dl" },
            h("dt", null, pl.t0.label), h("dd", null, pl.t0.native ? "native value" : addrView(ctx.env, pl.t0.address, `${pl.t0.label} address`)),
            h("dt", null, pl.t1.label), h("dd", null, addrView(ctx.env, pl.t1.address, `${pl.t1.label} address`)),
            h("dt", null, "Fee tier"), h("dd", null, feeLabel(pl.lpFee ?? pl.key.fee)),
            h("dt", null, "Hooks"), h("dd", null, pl.key.hooks === V4.ZERO ? "none" : addrView(ctx.env, pl.key.hooks, "hooks address"))),
          rawDetails("Details", [
            ["Pool id", h("span", null, h("span", { title: pl.id }, short(pl.id)), copyBtn(pl.id, "pool id"))],
            ["Active liquidity", pl.liquidity === null ? "-" : fmtL(pl.liquidity)],
            ["Current tick", String(pl.tick)],
            ["sqrtPriceX96", pl.sqrtP === null ? "-" : pl.sqrtP.toString()],
            ["Tick spacing", String(pl.key.tickSpacing)],
            ["Created", `block ${pl.createdBlock.toLocaleString("en-US")}`],
          ])))),
      h("section", { class: "uni-sec" }, h("h3", null, "Transactions"), txBox));
    const stat = (k, v, small, key) => h("div", null, h("div", { class: "k" }, k), h("div", { class: "v", "data-k": key || null }, v, small ? h("small", null, small) : null));
    const renderStats = () => {
      const s = pl.stats;
      const tvl = tvlQ(pl);
      const apr = aprOf(pl);
      // Pool balances as a bar: each side's share of the TVL.
      let bal = "…";
      if (s && s.pooled0 !== null) {
        const v0 = valueQ(pl, s.pooled0, 0n), v1 = valueQ(pl, 0n, s.pooled1);
        const share0 = v0 + v1 > 0 ? v0 / (v0 + v1) : 0.5;
        bal = h("div", { class: "uni-bal" }, h("div", { class: "uni-balrow" }, tokAmt(s.pooled0, pl.t0), tokAmt(s.pooled1, pl.t1)),
          h("div", { class: "uni-balbar", role: "img", "aria-label": `${(share0 * 100).toFixed(0)}% ${pl.t0.label}, ${(100 - share0 * 100).toFixed(0)}% ${pl.t1.label} by value` },
            h("i", { style: `width:${(share0 * 100).toFixed(2)}%` })));
      }
      statsBox.replaceChildren(
        h("div", { class: "wide" }, h("div", { class: "k" }, "Pool balances"), h("div", { class: "v" }, bal)),
        stat("TVL", tvl === null ? "…" : fmtQ(tvl, q), null, "tvl"),
        stat("Volume, 24 h", s ? fmtQ(s.volQ, q) : "…", s ? `${s.n24} swap${s.n24 === 1 ? "" : "s"}` : null, "vol"),
        stat("Fees, 24 h", s ? fmtQ(s.feesQ, q) : "…", null, "fees"),
        stat("Fee APR, 24 h", !s ? "…" : apr === null ? "-" : `${(apr * 100).toFixed(2)}%`));
    };
    renderStats();
    try {
      const ev = await store.loadEvents();
      renderStats();
      chartBox.replaceChildren(priceChart(ctx, pl, ev.head));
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

/// A block time as axis text: the hour within a day, else the date.
function timeLabel(ts, span) {
  const d = new Date(ts * 1000);
  if (span < 2 * 86400) return d.toLocaleString("en-US", { month: "short", day: "numeric", hour: "2-digit", minute: "2-digit", hour12: false });
  return d.toLocaleDateString("en-US", { month: "short", day: "numeric" });
}

const SVGNS = "http://www.w3.org/2000/svg";
const s = (tag, attrs, ...kids) => {
  const el = document.createElementNS(SVGNS, tag);
  for (const [k, v] of Object.entries(attrs || {})) el.setAttribute(k, v);
  for (const k of kids) el.append(k);
  return el;
};

/// Price after each swap (the Swap log's sqrtPriceX96) from the pool's
/// initial price, held to the latest block: a step line over blocks with the
/// x axis labelled in block time (timestamps of the labelled blocks, read
/// from the chain). One series: no legend.
function priceChart(ctx, pl, head) {
  const qp = (sqrtP) => quotePrice(pl, sqrtP);
  const pts = [{ block: pl.createdBlock, p: qp(pl.initSqrtP), what: "pool created" }];
  for (const sw of [...pl.stats.swaps].sort((a, b) => a.block - b.block)) pts.push({ block: sw.block, p: qp(sw.sqrtP), what: "after a swap" });
  const data = pts.filter((x) => x.p !== null && isFinite(x.p));
  if (data.length < 2) return h("p", { class: "uni-loading" }, "No swaps yet: the chart starts with the first swap.");
  const last = Math.max(head || 0, data.at(-1).block);
  const W = 600, H = 220, L = 56, R = 12, T = 22, B = 30;
  let [x0, x1] = [data[0].block, last];
  if (x0 === x1) x1 = x0 + 1;
  const ys = data.map((d) => d.p);
  let [y0, y1] = [Math.min(...ys), Math.max(...ys)];
  if (y0 === y1) { y0 *= 0.99; y1 *= 1.01; }
  const pad = (y1 - y0) * 0.2;
  y0 -= pad; y1 += pad;
  const X = (b) => L + ((b - x0) / (x1 - x0)) * (W - L - R);
  const Y = (p) => T + (1 - (p - y0) / (y1 - y0)) * (H - T - B);
  const q = qTok(pl), o = oTok(pl);
  const svg = s("svg", { viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": `Price of ${o.label} in ${q.label} after each of ${data.length - 1} swaps, from ${fmtNum(data[0].p)} to ${fmtNum(data.at(-1).p)}` });
  const defs = s("defs", null, s("linearGradient", { id: `uni-g-${pl.id.slice(2, 10)}`, x1: "0", x2: "0", y1: "0", y2: "1" },
    s("stop", { offset: "0", "stop-color": "currentColor", "stop-opacity": ".18" }), s("stop", { offset: "1", "stop-color": "currentColor", "stop-opacity": "0" })));
  svg.append(defs);
  for (let i = 0; i <= 2; i++) {
    const v = y0 + ((y1 - y0) * (i + 0.5)) / 3;
    svg.append(s("line", { class: "grid", x1: L, x2: W - R, y1: Y(v), y2: Y(v) }), s("text", { class: "ax", x: L - 8, y: Y(v) + 4, "text-anchor": "end" }, axisNum(v, y1 - y0)));
  }
  // x of each point by block, then spread so swaps close in time stay
  // GAP apart (a burst of swaps reads as steps, not a spike at the edge),
  // keeping the last price level for at least END before the latest block.
  const GAP = Math.min(28, (W - L - R) / (data.length + 2)), END = GAP * 1.5;
  const px = data.map((pt) => X(pt.block));
  for (let i = 1; i < px.length; i++) px[i] = Math.max(px[i], px[i - 1] + GAP);
  let lim = X(last) - END;
  for (let i = px.length - 1; i > 0 && px[i] > lim; i--) { px[i] = lim; lim -= GAP; }
  // Step line: the price holds until the next swap, then to the latest block.
  let d = `M${px[0]},${Y(data[0].p)}`;
  for (let i = 1; i < data.length; i++) d += ` H${px[i]} V${Y(data[i].p)}`;
  d += ` H${X(last)}`;
  svg.append(s("path", { class: "area", d: `${d} V${H - B} H${px[0]} Z`, fill: `url(#uni-g-${pl.id.slice(2, 10)})` }), s("path", { class: "ln", d }));
  svg.append(s("circle", { class: "dot now", cx: X(last), cy: Y(data.at(-1).p), r: 3.5 }));
  // X axis: block times at the start, the middle and the end.
  const ticks = [[x0, "start"], [Math.round((x0 + last) / 2), "middle"], [last, "end"]];
  const labels = ticks.map(([b, anchor]) => {
    const t = s("text", { class: "ax", x: X(b), y: H - 7, "text-anchor": anchor }, "");
    svg.append(t);
    return [b, t];
  });
  Promise.all(labels.map(([b]) => ctx.store.blockTime(b).catch(() => null))).then((ts) => {
    const span = ts[0] && ts[2] ? ts[2] - ts[0] : 0;
    labels.forEach(([b, t], i) => { t.textContent = ts[i] ? (b === last ? "now" : timeLabel(ts[i], span)) : `block ${b.toLocaleString("en-US")}`; });
  });
  const hair = s("line", { class: "hair", y1: T, y2: H - B, visibility: "hidden" });
  const dot = s("circle", { class: "dot", r: 4, visibility: "hidden" });
  const hit = s("rect", { x: L, y: 0, width: W - L - R, height: H, fill: "transparent" });
  svg.append(hair, dot, hit);
  const tip = h("div", { class: "uni-tip", hidden: true });
  const wrap = h("div", { class: "uni-chart" }, svg, tip);
  let shownBlock = null;
  hit.addEventListener("pointermove", (ev) => {
    const r = svg.getBoundingClientRect();
    const mx = ((ev.clientX - r.left) / r.width) * W;
    let bi = 0;
    for (let i = 0; i < px.length; i++) if (px[i] <= mx) bi = i;
    const best = data[bi];
    const cx = px[bi], cy = Y(best.p);
    for (const [el, k, v] of [[hair, "x1", cx], [hair, "x2", cx], [dot, "cx", cx], [dot, "cy", cy]]) el.setAttribute(k, v);
    hair.setAttribute("visibility", "visible");
    dot.setAttribute("visibility", "visible");
    tip.hidden = false;
    tip.style.left = `${(cx / W) * r.width}px`;
    tip.style.top = `${(cy / H) * r.height}px`;
    if (shownBlock === best.block) return;
    shownBlock = best.block;
    const head = `${fmtNum(best.p)} ${q.label}, ${best.what}`;
    tip.textContent = head;
    ctx.store.blockTime(best.block).then((ts) => { if (ts && shownBlock === best.block) tip.textContent = `${head}, ${new Date(ts * 1000).toLocaleString("en-US", { month: "short", day: "numeric", hour: "2-digit", minute: "2-digit", hour12: false })}`; }, () => {});
  });
  hit.addEventListener("pointerleave", () => { hair.setAttribute("visibility", "hidden"); dot.setAttribute("visibility", "hidden"); tip.hidden = true; shownBlock = null; });
  const table = h("details", { class: "uni-raw" }, h("summary", null, "Data"),
    h("div", { class: "table uni-table", style: "margin-top:6px;max-height:220px;overflow:auto" }, h("table", null,
      h("thead", null, h("tr", null, h("th", null, "Block"), h("th", null, `Price (${q.label} per ${o.label})`), h("th", null, "Point"))),
      h("tbody", null, data.map((pt) => h("tr", null, h("td", { class: "num" }, pt.block.toLocaleString("en-US")), h("td", { class: "num" }, fmtNum(pt.p)), h("td", null, pt.what)))))));
  return h("div", null, wrap, table);
}

export { priceOf };
