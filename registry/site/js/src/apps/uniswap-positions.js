// Uniswap v4 app: positions. The list (PositionManager NFTs the account
// owns, with range, in-range status, amounts and fees owed), a position's
// page (add liquidity, remove a share, collect fees) and the new position
// flow (pair, fee tier or a new pool with its starting price, price range,
// deposit amounts). Each action is one wallet transaction: the Permit2
// approvals still missing, then PositionManager calls. Native STRK goes as
// value; what the PositionManager does not use is swept back to the account.

import * as V4 from "./v4.js";
import { feeLabel } from "./uniswap-data.js";
import { slipText } from "./uniswap-swap.js";
import {
  h, account, errText, parseAmount, fmtPlain, fmtAmt, fmtNum, fmtL, fmtQ, deadline, tokenButton, tokenIcon, pairIcons, pairName, pickToken, modal, submit,
  errorBox, emptyBox, skeleton, tokAmt, rawDetails,
} from "./uniswap-ui.js";
import { quoteSide, valueQ } from "./uniswap-data.js";
import { connectButton } from "./common.js";
import { getAddress } from "ethers";

const sqrtAt = V4.sqrtPriceAtTick;
const priceAt = (pl, t) => V4.priceAtTick(t, pl.t0.decimals, pl.t1.decimals);
const isFull = (key, tl, tu) => tl <= V4.minUsableTick(key.tickSpacing) && tu >= V4.maxUsableTick(key.tickSpacing);

function statusOf(p) {
  if (p.liquidity === 0n) return ["closed", "Closed"];
  if (p.inRange === undefined) return ["", "Status unknown"];
  return p.inRange ? ["in", "In range"] : ["out", "Out of range"];
}

function rangeText(pl, tl, tu) {
  if (isFull(pl.key, tl, tu)) return "Full range";
  return `${fmtNum(priceAt(pl, tl))} to ${fmtNum(priceAt(pl, tu))} ${pl.t1.label} per ${pl.t0.label}`;
}

/// A bar with the range and the current price marked, on a log price scale.
function rangeBar(pl, tl, tu) {
  if (pl.tick === null || pl.tick === undefined) return null;
  const full = isFull(pl.key, tl, tu);
  const span = full ? 1 : Math.max(tu - tl, 1);
  const lo = full ? 0 : tl - span * 0.5, hi = full ? 1 : tu + span * 0.5;
  const pos = (t) => Math.max(0, Math.min(100, ((t - lo) / (hi - lo)) * 100));
  const band = full ? [0, 100] : [pos(tl), pos(tu)];
  const cur = full ? 50 : pos(pl.tick);
  return h("div", { class: "uni-range", role: "img", "aria-label": `range ${rangeText(pl, tl, tu)}, current price ${fmtNum(V4.price(pl.sqrtP, pl.t0.decimals, pl.t1.decimals))}` },
    h("div", { class: "band", style: `left:${band[0]}%;width:${Math.max(band[1] - band[0], 1)}%` }),
    h("div", { class: "cur", style: `left:calc(${cur}% - 1px)`, "data-label": "current" }));
}

// ---------------------------------------------------------------- list

export function positionsView(ctx, box) {
  const { store, u } = ctx;
  const head = h("div", { class: "uni-head" }, h("h2", null, "Your positions"), h("span", { class: "grow" }), u.positionManager ? h("a", { class: "btn primary sm", href: "#/positions/new" }, "New position") : null);
  const body = h("div", { style: "margin-top:16px" });
  box.replaceChildren(head, body, ctx.sideFor("positions"));
  if (!u.positionManager) {
    body.replaceChildren(emptyBox("The PositionManager is not deployed yet", "Positions open once it is."));
    return;
  }
  const me = account(ctx.env);
  if (!me) {
    body.replaceChildren(emptyBox("Connect a wallet to see your positions", "Positions are PositionManager NFTs; reading them needs the account.", connectButton()));
    return;
  }
  let filter = "all";
  let list = [];
  const seg = h("div", { class: "uni-seg", role: "group", "aria-label": "Filter positions" });
  const cards = h("div", { class: "uni-poscards" });
  const renderCards = () => {
    const shown = list.filter((p) => filter === "all" || statusOf(p)[0] === filter);
    seg.replaceChildren(...[["all", "All"], ["in", "In range"], ["out", "Out of range"], ["closed", "Closed"]].map(([k, t]) =>
      h("button", { type: "button", "aria-pressed": String(filter === k), onclick: () => { filter = k; renderCards(); } }, `${t} (${k === "all" ? list.length : list.filter((p) => statusOf(p)[0] === k).length})`)));
    if (!shown.length) {
      cards.replaceChildren(emptyBox(list.length ? "No positions with this status" : "No positions", list.length ? null : "Your liquidity positions appear here once you add liquidity to a pool.",
        list.length ? null : h("a", { class: "btn primary sm", href: "#/positions/new" }, "New position")));
      return;
    }
    cards.replaceChildren(...shown.map((p) => {
      const pl = p.pool;
      const [cls, txt] = statusOf(p);
      const col = (k, ...v) => h("div", { class: "uni-poscol" }, h("div", { class: "k" }, k), ...v);
      return h("a", { class: "uni-pos", href: `#/position/${p.id}`, "data-pos": String(p.id) },
        h("div", { class: "uni-posmain" }, pairIcons(pl.t0, pl.t1, 32),
          h("div", { style: "min-width:0" },
            h("div", { class: "uni-postitle" }, h("b", null, pairName(pl)), h("span", { class: "uni-chiptag" }, feeLabel(p.key.fee)), h("span", { class: "uni-posid" }, `#${p.id}`)),
            h("div", { class: "uni-posmeta" }, h("span", { class: `uni-st ${cls}` }, txt), h("span", { class: "faint" }, rangeText(pl, p.tickLower, p.tickUpper))))),
        col("Liquidity", p.amount0 === null ? h("div", null, "-") : [h("div", null, tokAmt(p.amount0, pl.t0, 16)), h("div", null, tokAmt(p.amount1, pl.t1, 16))]),
        col("Fees owed", p.fees0 === null ? h("div", null, "-") : [h("div", null, tokAmt(p.fees0, pl.t0, 16)), h("div", null, tokAmt(p.fees1, pl.t1, 16))]));
    }));
  };
  const load = async () => {
    body.replaceChildren(skeleton(2, "Reading your positions"));
    try {
      list = await store.positions(me);
    } catch (e) {
      body.replaceChildren(errorBox(`Could not read positions: ${errText(e)}`, load));
      return;
    }
    body.replaceChildren(seg, h("div", { style: "height:12px" }), cards);
    renderCards();
  };
  load();
}

// ---------------------------------------------------------------- one position

export function positionView(ctx, box, id) {
  const { store, u } = ctx;
  if (!u.positionManager) {
    box.replaceChildren(emptyBox("The PositionManager is not deployed yet", null));
    return;
  }
  const status = h("div", { class: "uni-status", "aria-live": "polite" });
  const load = async () => {
    box.replaceChildren(skeleton(4, `Reading position #${id}`));
    let p;
    try {
      p = await store.position(id);
    } catch (e) {
      box.replaceChildren(errorBox(`Could not read position #${id}: ${errText(e)}`, load));
      return;
    }
    if (!p) {
      box.replaceChildren(emptyBox(`Position #${id} does not exist`, "It was never minted or it was burned.", h("a", { class: "btn sm", href: "#/positions" }, "Your positions")));
      return;
    }
    const pl = p.pool;
    const me = account(ctx.env);
    const mine = me && p.owner && p.owner.toLowerCase() === me.toLowerCase();
    const [cls, txt] = statusOf(p);
    const cur = pl.sqrtP === null ? null : V4.price(pl.sqrtP, pl.t0.decimals, pl.t1.decimals);
    const full = isFull(p.key, p.tickLower, p.tickUpper);
    const priceBox = (k, v) => h("div", { class: "uni-pricebox" }, h("div", { class: "k" }, k), h("b", { class: "num" }, v), h("div", { class: "u" }, `${pl.t1.label} per ${pl.t0.label}`));
    const actions = h("div");
    const qt = quoteSide(pl) === 1 ? pl.t1 : pl.t0;
    // Both amounts as one figure in the pool's quote token, at the current price.
    const valueOf = (a0, a1) => {
      const v = a0 === null || a1 === null ? null : valueQ(pl, a0, a1);
      return v === null ? null : h("div", { class: "uni-bigval num" }, fmtQ(v, qt));
    };
    box.replaceChildren(
      h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/positions" }, "Your positions"), " / ", `#${p.id}`),
      h("div", { class: "uni-head", style: "margin-top:10px" }, pairIcons(pl.t0, pl.t1), h("h2", null, pairName(pl)), h("span", { class: "uni-chiptag" }, feeLabel(p.key.fee)),
        h("span", { class: `uni-st ${cls}` }, txt), h("span", { class: "grow" }), h("a", { class: "btn sm", href: `#/pool/${pl.id}` }, "Pool"),
        // The position is an ERC721: its card on the marketplace (list it, or see offers).
        ctx.env.cfg.seaport && ctx.u.positionManager ? h("a", { class: "btn sm", href: `${ctx.env.cfg.seaport}#/item/${getAddress(ctx.u.positionManager.evm)}/${p.id}` }, mine ? "Sell on Seaport" : "View on Seaport") : null),
      !mine ? h("p", { class: "faint sm" }, me ? `Owned by ${p.owner}; only the owner can change it.` : "Connect the owner's wallet to change this position.") : "",
      h("div", { class: "uni-grid", style: "margin-top:16px" },
        h("div", null,
          h("div", { class: "uni-panel" }, h("h3", null, "Liquidity"),
            valueOf(p.amount0, p.amount1),
            h("dl", { class: "uni-dl uni-tokdl" },
              h("dt", null, tokenIcon(pl.t0, 20), pl.t0.label), h("dd", null, p.amount0 === null ? "-" : fmtAmt(p.amount0, pl.t0)),
              h("dt", null, tokenIcon(pl.t1, 20), pl.t1.label), h("dd", null, p.amount1 === null ? "-" : fmtAmt(p.amount1, pl.t1)))),
          h("div", { class: "uni-panel" }, h("h3", null, "Fees owed"),
            valueOf(p.fees0, p.fees1),
            h("dl", { class: "uni-dl uni-tokdl" },
              h("dt", null, tokenIcon(pl.t0, 20), pl.t0.label), h("dd", { "data-k": "fees0" }, p.fees0 === null ? "-" : fmtAmt(p.fees0, pl.t0)),
              h("dt", null, tokenIcon(pl.t1, 20), pl.t1.label), h("dd", { "data-k": "fees1" }, p.fees1 === null ? "-" : fmtAmt(p.fees1, pl.t1))),
          mine && (p.fees0 || p.fees1) ? h("div", { class: "factions", style: "margin-top:10px" }, h("button", { type: "button", class: "btn primary sm", onclick: () => collect(p) }, "Collect fees")) : null),
          h("div", { class: "uni-panel" }, h("h3", null, "Price range"),
            full ? h("p", null, "Full range: the position earns fees at every price.") : h("div", { class: "uni-two" }, priceBox("Min price", fmtNum(priceAt(pl, p.tickLower))), priceBox("Max price", fmtNum(priceAt(pl, p.tickUpper)))),
            rangeBar(pl, p.tickLower, p.tickUpper),
            h("p", { class: "sm", style: "margin-top:20px" }, `Current price: ${cur === null ? "-" : fmtNum(cur)} ${pl.t1.label} per ${pl.t0.label}`),
            rawDetails("Details", [
              ["Liquidity", fmtL(p.liquidity)],
              ["Ticks", `${p.tickLower} to ${p.tickUpper}`],
              ["Tick spacing", String(p.key.tickSpacing)],
              ["Current tick", pl.tick === null || pl.tick === undefined ? "-" : String(pl.tick)],
            ]))),
        h("div", null, h("div", { class: "uni-panel" }, actions, status))));
    if (!mine) { actions.replaceChildren(h("p", { class: "faint sm" }, "Add and remove liquidity open for the owner's account.")); return; }
    let tab = p.liquidity === 0n ? "add" : "remove";
    const renderTab = () => {
      const seg = h("div", { class: "uni-seg", role: "group", style: "margin-bottom:14px" },
        ...[["add", "Add liquidity"], ["remove", "Remove liquidity"]].map(([k, t]) => h("button", { type: "button", "aria-pressed": String(tab === k), onclick: () => { tab = k; renderTab(); } }, t)));
      actions.replaceChildren(seg, tab === "add" ? addForm(ctx, p, status) : removeForm(ctx, p, status));
    };
    renderTab();
  };

  const collect = async (p) => {
    const me = account(ctx.env);
    const pl = p.pool;
    const posm = store.posm;
    const data = V4.decreaseLiquidity(p.key, p.id, 0n, 0n, 0n, me);
    const tx = await posm.getFunction("modifyLiquidities").populateTransaction(data, deadline(ctx));
    await submit(ctx, status, `Collect fees of position #${p.id}: ${fmtAmt(p.fees0 || 0n, pl.t0)} ${pl.t0.label} and ${fmtAmt(p.fees1 || 0n, pl.t1)} ${pl.t1.label}`,
      [{ to: tx.to, data: tx.data, value: 0n, label: `PositionManager.modifyLiquidities(DECREASE_LIQUIDITY #${p.id} 0, TAKE_PAIR to you)` }]);
  };
  ctx.onRefresh(load);
  load();
}

/// Two amount boxes tied by a range: typing one sets the other. opts: { pool, sqrtP(), ticks(), onchange }.
function depositBoxes(ctx, pl, opts) {
  const mk = (t, side) => {
    const inp = h("input", { class: "uni-amt", inputmode: "decimal", placeholder: "0", autocomplete: "off", "aria-label": `${t.label} amount`, "data-role": `amount${side}` });
    const bal = h("span");
    const note = h("span");
    const boxEl = h("div", { class: "uni-box" }, h("div", { class: "uni-row" }, inp, h("span", { class: "uni-tok", style: "cursor:default" }, tokenIcon(t), t.label)), h("div", { class: "uni-sub" }, note, bal));
    return { t, inp, bal, note, boxEl, balance: null };
  };
  const b0 = mk(pl.t0, 0), b1 = mk(pl.t1, 1);
  let last = 0;
  const st = { L: null, a0: 0n, a1: 0n, error: null };
  const compute = () => {
    st.L = null; st.error = null; st.a0 = 0n; st.a1 = 0n;
    const r = opts.ticks();
    const sqrtP = opts.sqrtP();
    if (r.error) { st.error = r.error; return; }
    if (sqrtP === null) { st.error = "set the starting price"; return; }
    const sa = sqrtAt(r.tl), sb = sqrtAt(r.tu);
    const need0 = sqrtP < sb, need1 = sqrtP > sa;
    b0.inp.disabled = !need0; b1.inp.disabled = !need1;
    b0.note.textContent = need0 ? "" : `Out of range: no ${pl.t0.label}`;
    b1.note.textContent = need1 ? "" : `Out of range: no ${pl.t1.label}`;
    if (!need0) b0.inp.value = ""; if (!need1) b1.inp.value = "";
    const src = (last === 0 && need0) || !need1 ? b0 : b1;
    const other = src === b0 ? b1 : b0;
    let v;
    try {
      v = src.inp.value.trim() ? parseAmount(src.inp.value, src.t.decimals) : 0n;
    } catch (e) { st.error = e.message; return; }
    if (v === 0n) { if (other.inp !== document.activeElement) other.inp.value = ""; st.error = "enter an amount"; return; }
    const L = src === b0 ? V4.liquidityForAmount0(sqrtP, sa, sb, v) : V4.liquidityForAmount1(sqrtP, sa, sb, v);
    if (!L) { st.error = "these amounts give no liquidity in this range"; return; }
    const [a0, a1] = V4.amountsForLiquidity(sqrtP, sa, sb, L, true);
    Object.assign(st, { L, a0, a1 });
    const ov = src === b0 ? a1 : a0;
    if ((src === b0 ? need1 : need0)) other.inp.value = fmtPlain(ov, other.t.decimals);
  };
  b0.inp.addEventListener("input", () => { last = 0; compute(); opts.onchange(); });
  b1.inp.addEventListener("input", () => { last = 1; compute(); opts.onchange(); });
  const readBalances = async () => {
    const me = account(ctx.env);
    for (const b of [b0, b1]) {
      b.balance = null;
      b.bal.replaceChildren();
      if (!me) continue;
      try {
        b.balance = await ctx.store.balance(b.t);
        b.bal.replaceChildren(`Balance: ${fmtAmt(b.balance, b.t)} `, b.balance > 0n ? h("button", { type: "button", class: "lnk", onclick: () => { if (b.inp.disabled) return; b.inp.value = fmtPlain(b.balance, b.t.decimals); last = b === b0 ? 0 : 1; compute(); opts.onchange(); } }, "Max") : "");
      } catch (e) { b.bal.textContent = "Balance: -"; }
    }
    opts.onchange();
  };
  readBalances();
  return { el: h("div", { style: "display:grid;gap:4px" }, b0.boxEl, b1.boxEl), st, compute, b0, b1 };
}

/// The calls that pay a deposit: Permit2 approvals for each ERC20 side, then `action`.
async function depositCalls(ctx, pl, max0, max1) {
  const spender = ctx.u.positionManager.evm;
  return [...(await ctx.store.permit2Calls(pl.t0, spender, "PositionManager", max0, fmtAmt)), ...(await ctx.store.permit2Calls(pl.t1, spender, "PositionManager", max1, fmtAmt))];
}

/// The deposit button: Connect / errors / Insufficient balance / the action.
function depositCta(ctx, dep, text, onclick) {
  const b = h("button", { type: "button", class: "btn primary uni-cta stick-cta" }, text);
  const hint = h("div", { class: "uni-hint" });
  const update = () => {
    const st = dep.st;
    const bps = BigInt(ctx.settings.slippageBps);
    hint.replaceChildren();
    let t = text, ok = false, fn = null;
    if (!account(ctx.env)) { t = "Connect wallet"; ok = true; fn = () => ctx.connect(); }
    else if (st.error) t = st.error[0].toUpperCase() + st.error.slice(1);
    else {
      const short = [dep.b0, dep.b1].find((b) => b.balance !== null && (b === dep.b0 ? st.a0 : st.a1) > b.balance);
      if (short) {
        t = `Insufficient ${short.t.label} balance`;
        if (short.t.slug === "test-usd" && ctx.faucetEl) hint.append(h("a", { href: "#faucet", onclick: (e) => { e.preventDefault(); ctx.faucetEl.scrollIntoView({ block: "center" }); } }, "Get test tUSD"), ctx.env.shellFaucet ? " from the faucet above." : " from the faucet below.");
      } else { ok = true; fn = () => onclick({ ...st, max0: st.a0 === 0n ? 0n : (st.a0 * (10000n + bps)) / 10000n + 1n, max1: st.a1 === 0n ? 0n : (st.a1 * (10000n + bps)) / 10000n + 1n }); }
    }
    b.textContent = t;
    b.disabled = !ok;
    b.onclick = fn;
  };
  return { el: h("div", null, b, hint), update };
}

/// Review a list of calls in a dialog; resolves true on confirm.
function reviewCalls(title, summary, calls, confirmText) {
  return new Promise((resolve) => {
    const { dlg, body, close } = modal(title);
    let ok = false;
    dlg.addEventListener("close", () => resolve(ok));
    const go = h("button", { type: "button", class: "btn primary uni-cta", onclick: () => { ok = true; close(); } }, confirmText);
    body.append(h("div", { class: "uni-review" }, ...summary,
      h("div", { class: "faint sm" }, calls.length === 1 ? "One wallet transaction, one call:" : `One wallet transaction, ${calls.length} calls in order (if one reverts, none applies):`),
      h("ol", { class: "calls sm mono" }, calls.map((c) => h("li", null, c.label))), go));
  });
}

function addForm(ctx, p, status) {
  const pl = p.pool;
  const cta = { update: () => {} };
  const dep = depositBoxes(ctx, pl, { sqrtP: () => pl.sqrtP, ticks: () => ({ tl: p.tickLower, tu: p.tickUpper }), onchange: () => cta.update() });
  Object.assign(cta, depositCta(ctx, dep, "Add liquidity", async (st) => {
    const me = account(ctx.env);
    const data = V4.increaseLiquidity(p.key, p.id, st.L, st.max0, st.max1, me);
    const value = pl.t0.native ? st.max0 : 0n;
    const tx = await ctx.store.posm.getFunction("modifyLiquidities").populateTransaction(data, deadline(ctx), ...(value ? [{ value }] : []));
    const calls = [...(await depositCalls(ctx, pl, st.max0, st.max1)),
      { to: tx.to, data: tx.data, value, label: `PositionManager.modifyLiquidities(INCREASE_LIQUIDITY #${p.id}, CLOSE_CURRENCY x2${value ? ", SWEEP" : ""})` }];
    const what = `${fmtAmt(st.a0, pl.t0)} ${pl.t0.label} and ${fmtAmt(st.a1, pl.t1)} ${pl.t1.label}`;
    if (!(await reviewCalls("Add liquidity", [h("p", null, `Add ${what} to position #${p.id}. Max slippage ${slipText(ctx)}. Fees owed are collected in the same transaction.`)], calls, "Add liquidity"))) return;
    await submit(ctx, status, `Add ${what} to position #${p.id}`, calls);
  }));
  cta.update();
  return h("div", { style: "display:grid;gap:8px" }, dep.el, cta.el);
}

function removeForm(ctx, p, status) {
  const pl = p.pool;
  if (p.liquidity === 0n) return h("p", { class: "faint sm" }, "This position holds no liquidity. Collect any fees owed with Collect fees.");
  let pct = 100;
  const big = h("div", { class: "uni-bigpct" });
  const slider = h("input", { type: "range", min: "1", max: "100", value: "100", class: "uni-slider", "aria-label": "Share of the position to remove, percent" });
  const chips = h("div", { class: "uni-pct" });
  const out = h("dl", { class: "uni-dl" });
  const go = h("button", { type: "button", class: "btn primary uni-cta" }, "Remove");
  const render = () => {
    big.textContent = `${pct}%`;
    slider.value = String(pct);
    chips.replaceChildren(...[25, 50, 75, 100].map((v) => h("button", { type: "button", "aria-pressed": String(pct === v), onclick: () => { pct = v; render(); } }, v === 100 ? "Max" : `${v}%`)));
    const L = (p.liquidity * BigInt(pct)) / 100n;
    const [a0, a1] = pl.sqrtP === null ? [null, null] : V4.amountsForLiquidity(pl.sqrtP, sqrtAt(p.tickLower), sqrtAt(p.tickUpper), L);
    out.replaceChildren(
      h("dt", null, `${pl.t0.label} removed`), h("dd", null, a0 === null ? "-" : fmtAmt(a0, pl.t0)),
      h("dt", null, `${pl.t1.label} removed`), h("dd", null, a1 === null ? "-" : fmtAmt(a1, pl.t1)),
      h("dt", null, "Fees collected"), h("dd", null, p.fees0 === null ? "-" : `${fmtAmt(p.fees0, pl.t0)} ${pl.t0.label} + ${fmtAmt(p.fees1, pl.t1)} ${pl.t1.label}`),
      h("dt", null, "Max slippage"), h("dd", null, slipText(ctx)));
    go.onclick = async () => {
      const me = account(ctx.env);
      const bps = BigInt(ctx.settings.slippageBps);
      const m0 = a0 === null ? 0n : (a0 * (10000n - bps)) / 10000n, m1 = a1 === null ? 0n : (a1 * (10000n - bps)) / 10000n;
      const data = V4.decreaseLiquidity(p.key, p.id, L, m0, m1, me);
      const tx = await ctx.store.posm.getFunction("modifyLiquidities").populateTransaction(data, deadline(ctx));
      const calls = [{ to: tx.to, data: tx.data, value: 0n, label: `PositionManager.modifyLiquidities(DECREASE_LIQUIDITY #${p.id} ${pct}%, TAKE_PAIR to you)` }];
      if (!(await reviewCalls("Remove liquidity", [h("p", null, `Remove ${pct}% of position #${p.id}: at least ${fmtAmt(m0, pl.t0)} ${pl.t0.label} and ${fmtAmt(m1, pl.t1)} ${pl.t1.label}, plus the fees owed, to your account.`)], calls, "Remove"))) return;
      await submit(ctx, status, `Remove ${pct}% of position #${p.id}`, calls);
    };
  };
  slider.addEventListener("input", () => { pct = Number(slider.value); render(); });
  render();
  return h("div", { style: "display:grid;gap:10px" }, big, slider, chips, out, go);
}

// ---------------------------------------------------------------- new position

/// A fee tier card's line: the pool's TVL in its quote token once the logs are read.
function tierText(pl) {
  const s = pl.stats;
  if (!s || s.pooled0 === null || pl.sqrtP === null) return pl.liquidity === 0n ? "no liquidity" : "pool exists";
  const v = valueQ(pl, s.pooled0, s.pooled1);
  return v > 0 ? `TVL ${fmtQ(v, quoteSide(pl) === 1 ? pl.t1 : pl.t0)}` : "no liquidity";
}

export function newPositionView(ctx, box, params) {
  const { store, u } = ctx;
  if (!u.positionManager || !u.permit2) {
    box.replaceChildren(emptyBox("Adding liquidity is off", `${!u.positionManager ? "The PositionManager" : "Permit2"} is not deployed yet.`));
    return;
  }
  const status = h("div", { class: "uni-status", "aria-live": "polite" });
  const s = { ta: null, tb: null, pool: null, tier: 3000, start: "", full: true, min: "", max: "" };
  const pairBox = h("div", { class: "uni-pairpick" });
  const tierBox = h("div");
  const step2 = h("div", { class: "uni-step" });
  box.replaceChildren(
    h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#/positions" }, "Your positions"), " / New position"),
    h("div", { class: "uni-head", style: "margin-top:10px" }, h("h2", null, "New position")),
    h("div", { class: "uni-grid", style: "margin-top:16px" },
      h("div", { class: "uni-panel uni-steps" },
        h("div", { class: "uni-step" }, h("h3", null, "1. Select pair"), pairBox),
        h("div", { class: "uni-step" }, h("h3", null, "Fee tier"), h("p", { class: "faint sm" }, "The share of each swap paid to liquidity providers."), tierBox),
        step2, status),
      ctx.sideFor("new")));

  const renderPair = () => {
    const pick = (side) => async () => {
      const t = await pickToken(ctx, { disabled: side === "a" ? s.tb : s.ta });
      if (!t) return;
      s[side === "a" ? "ta" : "tb"] = t;
      s.pool = null;
      renderPair();
    };
    pairBox.replaceChildren(tokenButton(s.ta, pick("a")), tokenButton(s.tb, pick("b")));
    renderTiers();
  };

  const renderTiers = () => {
    if (!s.ta || !s.tb) { tierBox.replaceChildren(h("p", { class: "faint sm" }, "Choose two tokens.")); step2.replaceChildren(); return; }
    const pools = store.poolsOf(s.ta.address, s.tb.address);
    const plain = (f) => pools.find((pl) => pl.key.fee === f.fee && pl.key.tickSpacing === f.tickSpacing && pl.key.hooks === V4.ZERO);
    const others = pools.filter((pl) => !V4.FEE_TIERS.some((f) => plain(f) === pl));
    if (!s.pool) s.pool = plain(V4.FEE_TIERS.find((f) => f.fee === s.tier)) || null;
    const card = (f) => {
      const pl = plain(f);
      const on = s.pool ? s.pool === pl : (!pl && s.tier === f.fee);
      return h("button", { type: "button", class: "uni-tier", "data-fee": String(f.fee), "aria-pressed": String(!!on), onclick: () => { s.tier = f.fee; s.pool = pl || null; renderTiers(); } },
        h("b", null, feeLabel(f.fee)), h("span", null, !pl ? "not created" : tierText(pl)));
    };
    tierBox.replaceChildren(h("div", { class: "uni-tiers" }, V4.FEE_TIERS.map(card)),
      others.length ? h("div", { style: "margin-top:8px" }, h("span", { class: "faint sm" }, "Other pools of this pair: "),
        ...others.map((pl) => h("button", { type: "button", class: "lnk", style: "margin-right:10px", "aria-pressed": String(s.pool === pl), onclick: () => { s.pool = pl; renderTiers(); } },
          `${feeLabel(pl.key.fee)}, spacing ${pl.key.tickSpacing}${pl.key.hooks !== V4.ZERO ? ", hooks" : ""}`))) : "");
    renderStep2();
  };

  const renderStep2 = async () => {
    const [c0, c1] = V4.sortCurrencies(s.ta.address, s.tb.address);
    const [t0, t1] = c0 === s.ta.address ? [s.ta, s.tb] : [s.tb, s.ta];
    const tier = V4.FEE_TIERS.find((f) => f.fee === s.tier);
    const isNew = !s.pool;
    const key = s.pool ? s.pool.key : { currency0: c0, currency1: c1, fee: tier.fee, tickSpacing: tier.tickSpacing, hooks: V4.ZERO };
    const pl = s.pool || { id: V4.poolId(key), key, t0, t1, sqrtP: null, tick: null };
    const sp = key.tickSpacing;
    const startIn = h("input", { type: "text", inputmode: "decimal", placeholder: "0", value: s.start, "aria-label": `Starting price, ${t1.label} per ${t0.label}`, "data-role": "start" });
    const startNote = h("div", { class: "note" });
    const sqrtP = () => {
      if (!isNew) return pl.sqrtP;
      try { return s.start.trim() ? V4.sqrtPriceFromPrice(s.start, t0.decimals, t1.decimals) : null; } catch (e) { return null; }
    };
    const curTick = () => { const q = sqrtP(); return q === null ? null : V4.tickAtSqrtPrice(q); };
    const minIn = h("input", { type: "text", inputmode: "decimal", value: s.min, "aria-label": "Min price", "data-role": "min" });
    const maxIn = h("input", { type: "text", inputmode: "decimal", value: s.max, "aria-label": "Max price", "data-role": "max" });
    const rangeNote = h("div", { class: "note" });
    const bar = h("div");
    const ticks = () => {
      if (s.full) return { tl: V4.minUsableTick(sp), tu: V4.maxUsableTick(sp) };
      try {
        const lo = Number(minIn.value), hi = Number(maxIn.value);
        if (!(lo > 0) || !(hi > 0)) return { error: "enter a min and a max price" };
        const tl = V4.nearestUsableTick(V4.tickAtPrice(lo, t0.decimals, t1.decimals), sp), tu = V4.nearestUsableTick(V4.tickAtPrice(hi, t0.decimals, t1.decimals), sp);
        if (tl >= tu) return { error: "the max price must be above the min price" };
        return { tl, tu };
      } catch (e) { return { error: e.message }; }
    };
    const preset = (f) => {
      const t = curTick();
      if (t === null) return;
      if (f === null) { s.full = true; } else {
        s.full = false;
        const p = V4.priceAtTick(t, t0.decimals, t1.decimals);
        minIn.value = String(Number((p * (1 - f)).toPrecision(6)));
        maxIn.value = String(Number((p * (1 + f)).toPrecision(6)));
        s.min = minIn.value; s.max = maxIn.value;
      }
      update();
    };
    const presets = h("div", { class: "uni-pct" });
    const stepBtns = (inp, which) => h("div", { class: "uni-stepbtns" }, ...[["-", -1], ["+", 1]].map(([t, d]) => h("button", { type: "button", "aria-label": `${which} price ${t === "-" ? "down" : "up"} one tick spacing`, onclick: () => {
      const r = ticks();
      if (r.error && !inp.value) return;
      const cur = which === "Min" ? r.tl : r.tu;
      if (cur === undefined) return;
      const nt = Math.max(V4.minUsableTick(sp), Math.min(V4.maxUsableTick(sp), cur + d * sp));
      inp.value = String(Number(V4.priceAtTick(nt, t0.decimals, t1.decimals).toPrecision(8)));
      s.full = false; s.min = minIn.value; s.max = maxIn.value; update();
    } }, t)));
    const rangeEl = h("div", { class: "uni-two" },
      h("div", { class: "uni-pricebox" }, h("div", { class: "k" }, "Min price"), minIn, h("div", { class: "u" }, `${t1.label} per ${t0.label}`), stepBtns(minIn, "Min")),
      h("div", { class: "uni-pricebox" }, h("div", { class: "k" }, "Max price"), maxIn, h("div", { class: "u" }, `${t1.label} per ${t0.label}`), stepBtns(maxIn, "Max")));
    const cta = { update: () => {} };
    const dep = depositBoxes(ctx, pl, { sqrtP, ticks, onchange: () => cta.update() });
    const slipLine = h("p", { class: "faint sm" });
    Object.assign(cta, depositCta(ctx, dep, "Review", async (st) => {
      const r = ticks();
      const me = account(ctx.env);
      const posm = ctx.store.posm;
      const data = V4.mintPosition(key, r.tl, r.tu, st.L, st.max0, st.max1, me);
      const value = t0.native ? st.max0 : 0n;
      const calls = [...(await depositCalls(ctx, pl, st.max0, st.max1))];
      if (isNew) {
        const init = await posm.getFunction("initializePool").populateTransaction(V4.keyTupleOf(key), sqrtP());
        calls.push({ to: init.to, data: init.data, value: 0n, label: `PositionManager.initializePool(${t0.label}/${t1.label} ${feeLabel(key.fee)}, starting price ${s.start} ${t1.label} per ${t0.label})` });
      }
      const mint = await posm.getFunction("modifyLiquidities").populateTransaction(data, deadline(ctx), ...(value ? [{ value }] : []));
      calls.push({ to: mint.to, data: mint.data, value, label: `PositionManager.modifyLiquidities(MINT_POSITION [${r.tl}, ${r.tu}], SETTLE_PAIR${value ? ", SWEEP" : ""})` });
      const what = `${fmtAmt(st.a0, t0)} ${t0.label} and ${fmtAmt(st.a1, t1)} ${t1.label}`;
      const ok = await reviewCalls(isNew ? "Create pool and position" : "Create position", [
        h("div", { class: "uni-inline" }, pairIcons(t0, t1), h("b", null, `${t0.label} / ${t1.label}`), h("span", { class: "uni-chiptag" }, feeLabel(key.fee)), isNew ? h("span", { class: "uni-tag" }, "new pool") : null),
        h("dl", { class: "uni-dl" },
          h("dt", null, "Deposit"), h("dd", null, what),
          h("dt", null, "Range"), h("dd", null, rangeText(pl, r.tl, r.tu)),
          h("dt", null, "Max slippage"), h("dd", null, slipText(ctx)))], calls, isNew ? "Create pool and position" : "Create position");
      if (!ok) return;
      const rc = await submit(ctx, status, `New position: ${what} in ${t0.label}/${t1.label} ${feeLabel(key.fee)}`, calls,
        { done: "Your position earns a share of the pool's swap fees while the price is in its range.", next: { label: "Your positions", onclick: () => { location.hash = "#/positions"; } } });
      if (rc) status.prepend(h("p", { class: "sm" }, "Position created. ", h("a", { href: "#/positions" }, "View your positions"), "."));
    }));
    function update() {
      presets.replaceChildren(...[[null, "Full range"], [0.5, "-50% / +50%"], [0.1, "-10% / +10%"], [0.02, "-2% / +2%"]].map(([f, t]) =>
        h("button", { type: "button", "aria-pressed": String(f === null ? s.full : false), onclick: () => preset(f) }, t)));
      rangeEl.hidden = s.full;
      const r = ticks();
      const q = sqrtP();
      startNote.replaceChildren();
      if (isNew && s.start.trim() && q === null) startNote.append(h("span", { class: "uni-bad" }, "Enter a price above 0, like 1.5."));
      rangeNote.replaceChildren(r.error ? h("span", { class: "faint" }, r.error) : h("span", { title: `ticks ${r.tl} to ${r.tu}, spacing ${sp}` }, `Range: ${rangeText(pl, r.tl, r.tu)}`));
      bar.replaceChildren();
      if (!r.error && q !== null) bar.append(rangeBar({ ...pl, sqrtP: q, tick: V4.tickAtSqrtPrice(q) }, r.tl, r.tu) || "");
      slipLine.textContent = `Max slippage ${slipText(ctx)}: the deposit may use up to that much more of each token if the price moves before it is included.`;
      dep.compute();
      cta.update();
    }
    startIn.addEventListener("input", () => { s.start = startIn.value; update(); });
    for (const [inp, k] of [[minIn, "min"], [maxIn, "max"]]) inp.addEventListener("input", () => { s[k] = inp.value; s.full = false; update(); });
    const cur = sqrtP();
    step2.replaceChildren(
      h("h3", null, "2. Set price range"),
      isNew ? h("div", { class: "fld" },
        h("p", { class: "sm" }, `No ${t0.label}/${t1.label} pool with this fee tier yet. You create it: set the starting price; the pool opens at it.`),
        h("label", null, h("span", { class: "pn" }, "Starting price"), h("span", { class: "ty" }, `${t1.label} per ${t0.label}`)), startIn, startNote)
        : h("p", { class: "sm" }, `Current price: ${fmtNum(V4.price(cur, t0.decimals, t1.decimals))} ${t1.label} per ${t0.label}`),
      presets, rangeEl, rangeNote, bar,
      h("h3", { style: "margin-top:18px" }, "3. Deposit tokens"), dep.el, slipLine, cta.el);
    update();
  };

  const init = async () => {
    try { await store.loadPools(); } catch (e) { tierBox.replaceChildren(errorBox(`Could not read pools: ${errText(e)}`, init)); return; }
    const pid = params.get("pool");
    const pl = pid && [...store.pools.values()].find((p) => p.id.toLowerCase() === pid.toLowerCase());
    if (pl) { s.ta = pl.t0; s.tb = pl.t1; s.pool = pl; s.tier = pl.key.fee; }
    else {
      const get = async (a) => (a ? store.currency(a).catch(() => null) : null);
      s.ta = (await get(params.get("a"))) || null;
      s.tb = (await get(params.get("b"))) || null;
      if (!s.ta && !s.tb) { s.ta = await store.currency(V4.ZERO); s.tb = await store.testUsd(); }
    }
    renderPair();
    // TVL of each existing tier once the logs are read (only the tier lines change).
    store.loadEvents().then(() => {
      if (!s.ta || !s.tb) return;
      for (const pl of store.poolsOf(s.ta.address, s.tb.address)) {
        const el = tierBox.querySelector(`.uni-tier[data-fee="${pl.key.fee}"] span`);
        if (el && pl.key.hooks === V4.ZERO) el.textContent = tierText(pl);
      }
    }, () => {});
  };
  init();
}
