// Uniswap v4 app: the swap card. Sell and buy boxes with a token selector,
// exact input or exact output (whichever box was typed in), a live V4Quoter
// quote over direct and two-pool routes, price impact against the pools'
// current prices, slippage and deadline settings, and a review step. The swap
// is one wallet transaction: the Permit2 approvals still missing, then
// UniversalRouter.execute(V4_SWAP). WRAP_ETH/UNWRAP_WETH are not offered: the
// router's WETH is address 0 on this deployment.

import { getAddress } from "ethers";
import * as V4 from "./v4.js";
import { Store, feeLabel } from "./uniswap-data.js";
import {
  h, account, errText, parseAmount, fmtPlain, fmtAmt, fmtNum, fmtPct, deadline, tokenButton, tokenIcon, pickToken, modal, submit, loading,
} from "./uniswap-ui.js";
import { icon, GEAR, ARROW_DOWN } from "./uniswap-icons.js";

const IMPACT_WARN = 0.05, IMPACT_HIGH = 0.15;
// Native STRK left in the account by Max: the Starknet fee is paid from the same balance.
const NATIVE_RESERVE = 10n ** 18n;

export function swapView(ctx, box, params) {
  const { store, u } = ctx;
  const st = ctx.swap;
  const missing = [["router", "UniversalRouter"], ["quoter", "V4Quoter"], ["permit2", "Permit2"]].filter(([k]) => !u[k]).map(([, n]) => n);

  const gearText = h("span");
  const gear = h("button", { type: "button", class: "uni-gear", "aria-expanded": "false", "aria-label": "Swap settings" }, gearText, icon(GEAR));
  const setGear = () => { gearText.textContent = ctx.settings.auto ? "" : `${slipText(ctx)} slippage`; };
  setGear();
  const settings = settingsPanel(ctx, () => { setGear(); refreshDetails(); });
  gear.addEventListener("click", () => { settings.hidden = !settings.hidden; gear.setAttribute("aria-expanded", String(!settings.hidden)); });

  const inAmt = h("input", { class: "uni-amt", inputmode: "decimal", placeholder: "0", autocomplete: "off", "aria-label": "Sell amount", "data-role": "sell" });
  const outAmt = h("input", { class: "uni-amt", inputmode: "decimal", placeholder: "0", autocomplete: "off", "aria-label": "Buy amount", "data-role": "buy" });
  const inTok = h("span"), outTok = h("span");
  const inBal = h("span"), outBal = h("span");
  const inNote = h("span"), outNote = h("span");
  const details = h("details", { class: "uni-quote", hidden: true });
  const cta = h("button", { type: "button", class: "btn primary uni-cta", disabled: true }, "Select a token");
  const status = h("div", { class: "uni-status", "aria-live": "polite" });
  const hint = h("div", { class: "uni-hint" });
  const flip = h("button", { type: "button", class: "uni-flip", "aria-label": "Switch sell and buy tokens" }, icon(ARROW_DOWN));

  box.replaceChildren(h("div", { class: "uni-center" },
    h("div", { class: "uni-card" },
      h("div", { class: "uni-cardhead" }, h("h2", null, "Swap"), gear), settings,
      h("div", { class: "uni-box" }, h("div", { class: "uni-lbl" }, "Sell"), h("div", { class: "uni-row" }, inAmt, inTok), h("div", { class: "uni-sub" }, inNote, inBal)),
      h("div", { class: "uni-flipwrap" }, flip),
      h("div", { class: "uni-box" }, h("div", { class: "uni-lbl" }, "Buy"), h("div", { class: "uni-row" }, outAmt, outTok), h("div", { class: "uni-sub" }, outNote, outBal)),
      details, cta, status),
    hint, ctx.sideFor("swap")));

  // Tokens from the link (#/swap?in=&out=), else the last choice, else native STRK -> tUSD.
  const init = async () => {
    const want = async (a) => (a ? store.currency(a).catch(() => null) : null);
    if (params.get("in") || params.get("out")) {
      st.tin = (await want(params.get("in"))) || st.tin;
      st.tout = (await want(params.get("out"))) || st.tout;
    }
    if (!st.tin && !st.tout) {
      st.tin = await store.currency(V4.ZERO);
      st.tout = await store.testUsd();
    }
    if (st.typed) (st.exact === "in" ? inAmt : outAmt).value = st.typed;
    renderTokens();
    requote();
  };

  let quote = null; // { route, amountIn, amountOut } for the current inputs
  let seq = 0;
  let timer = null;
  const balances = {};

  const renderTokens = () => {
    inTok.replaceChildren(tokenButton(st.tin, () => choose("in")));
    outTok.replaceChildren(tokenButton(st.tout, () => choose("out")));
    readBalances();
  };
  const choose = async (side) => {
    const t = await pickToken(ctx, {});
    if (!t) return;
    const other = side === "in" ? st.tout : st.tin;
    if (other && other.address === t.address) { [st.tin, st.tout] = [st.tout, st.tin]; } // picking the other side's token flips
    else if (side === "in") st.tin = t; else st.tout = t;
    renderTokens();
    requote();
  };
  flip.addEventListener("click", () => {
    [st.tin, st.tout] = [st.tout, st.tin];
    st.exact = st.exact === "in" ? "out" : "in";
    const typed = st.exact === "in" ? outAmt.value : inAmt.value;
    [inAmt.value, outAmt.value] = [outAmt.value, inAmt.value];
    st.typed = typed;
    renderTokens();
    requote();
  });

  const readBalances = async () => {
    const me = account(ctx.env);
    for (const [side, t, el] of [["in", st.tin, inBal], ["out", st.tout, outBal]]) {
      balances[side] = null;
      el.replaceChildren();
      if (!me || !t) continue;
      try {
        const b = await store.balance(t);
        balances[side] = b;
        const kids = [`Balance: ${fmtAmt(b, t)} ${t.label}`];
        // Native STRK also pays the Starknet fee: Max keeps NATIVE_RESERVE of it.
        const max = t.native ? (b > NATIVE_RESERVE ? b - NATIVE_RESERVE : 0n) : b;
        if (side === "in" && max > 0n) {
          kids.push(" ", h("button", { type: "button", class: "uni-max", title: t.native ? "Keeps 1 STRK for network fees" : null, onclick: () => { inAmt.value = fmtPlain(max, t.decimals); typedIn(); } }, "Max"));
        }
        el.replaceChildren(...kids);
      } catch (e) {
        el.textContent = "Balance: -";
      }
    }
    setCta();
  };

  const typedIn = () => { st.exact = "in"; st.typed = inAmt.value; requote(); };
  const typedOut = () => { st.exact = "out"; st.typed = outAmt.value; requote(); };
  inAmt.addEventListener("input", typedIn);
  outAmt.addEventListener("input", typedOut);

  let state = { kind: "idle" };
  const requote = () => {
    clearTimeout(timer);
    quote = null;
    const mine = ++seq;
    const exactIn = st.exact === "in";
    const src = exactIn ? inAmt : outAmt, dst = exactIn ? outAmt : inAmt;
    const tSrc = exactIn ? st.tin : st.tout;
    details.hidden = true;
    if (missing.length) return setState({ kind: "off" });
    if (!st.tin || !st.tout) return setState({ kind: "notoken" });
    let amt;
    try {
      amt = src.value.trim() ? parseAmount(src.value, tSrc.decimals) : 0n;
    } catch (e) {
      dst.value = "";
      return setState({ kind: "bad", text: e.message });
    }
    if (amt === 0n) { dst.value = ""; return setState({ kind: "noamount" }); }
    setState({ kind: "quoting" });
    timer = setTimeout(async () => {
      try {
        await store.loadPools();
        const r = await store.best(st.tin.address, st.tout.address, exactIn, amt);
        if (mine !== seq) return;
        if (r.error) { dst.value = ""; return setState({ kind: r.error, cause: r.cause }); }
        quote = r;
        dst.value = fmtPlain(exactIn ? r.amountOut : r.amountIn, (exactIn ? st.tout : st.tin).decimals);
        refreshDetails();
        setState({ kind: "quoted" });
      } catch (e) {
        if (mine === seq) setState({ kind: "error", text: errText(e) });
      }
    }, 300);
  };

  const bps = () => BigInt(ctx.settings.slippageBps);
  const limits = () => {
    if (!quote) return null;
    return st.exact === "in"
      ? { minOut: (quote.amountOut * (10000n - bps())) / 10000n, maxIn: quote.amountIn }
      : { minOut: quote.amountOut, maxIn: (quote.amountIn * (10000n + bps())) / 10000n + 1n };
  };

  function refreshDetails() {
    if (!quote) return;
    const { route, amountIn, amountOut } = quote;
    const impact = Store.impact(route, amountIn, amountOut);
    quote.impact = impact;
    const lim = limits();
    const rate = (Number(amountOut) / 10 ** st.tout.decimals) / (Number(amountIn) / 10 ** st.tin.decimals);
    const pathText = [st.tin.label, ...route.hops.map((hp) => (hp.zeroForOne ? hp.pool.t1 : hp.pool.t0).label)].join(" > ");
    const fees = route.hops.map((hp) => feeLabel(hp.pool.lpFee ?? hp.key.fee)).join(" + ");
    const lpFee = (amountIn * BigInt(route.hops[0].pool.lpFee ?? route.hops[0].key.fee)) / 1000000n;
    const impCls = impact === null ? "" : impact >= IMPACT_HIGH ? "uni-bad" : impact >= IMPACT_WARN ? "uni-warn" : "";
    details.replaceChildren(
      h("summary", null, h("span", null, `1 ${st.tin.label} = ${fmtNum(rate)} ${st.tout.label}`)),
      h("dl", { class: "uni-dl" },
        h("dt", null, "Price impact"), h("dd", { class: impCls, "data-k": "impact" }, impact === null ? "-" : fmtPct(impact)),
        h("dt", null, "Max slippage"), h("dd", null, slipText(ctx)),
        st.exact === "in"
          ? [h("dt", null, "Minimum received"), h("dd", { "data-k": "min" }, `${fmtAmt(lim.minOut, st.tout)} ${st.tout.label}`)]
          : [h("dt", null, "Maximum sent"), h("dd", { "data-k": "max" }, `${fmtAmt(lim.maxIn, st.tin)} ${st.tin.label}`)],
        h("dt", null, route.hops.length > 1 ? "Fee tiers" : "Fee tier"), h("dd", null, fees),
        h("dt", null, "LP fee (first pool)"), h("dd", null, `${fmtAmt(lpFee, st.tin)} ${st.tin.label}`),
        h("dt", null, "Route"), h("dd", { "data-k": "route" }, pathText),
        h("dt", null, "Quote"), h("dd", null, `V4Quoter, best of ${quote.considered} route${quote.considered === 1 ? "" : "s"}`),
      ));
    details.hidden = false;
  }

  function setState(s) {
    state = s;
    inNote.replaceChildren();
    outNote.replaceChildren();
    if (s.kind === "quoting") (st.exact === "in" ? outNote : inNote).append("Fetching quote…");
    setCta();
  }

  function setCta() {
    const me = account(ctx.env);
    let text = "Review swap", ok = false, warn = false, onclick = null;
    hint.replaceChildren();
    switch (state.kind) {
      case "off": text = `Swaps are off: ${missing.join(", ")} not deployed`; break;
      case "notoken": text = "Select a token"; break;
      case "noamount": text = "Enter an amount"; break;
      case "bad": text = state.text; break;
      case "quoting": text = "Fetching quote…"; break;
      case "no-route":
        text = "No pool for this pair";
        hint.append("No pool or two-pool route joins these tokens. ", h("a", { href: `#/positions/new?a=${st.tin.address}&b=${st.tout.address}` }, "Create a pool"), ".");
        break;
      case "no-quote": text = "Not enough liquidity"; if (state.cause) hint.append(`The quoter reverted: ${errText(state.cause)}`); break;
      case "error": text = "Quote failed"; hint.append(state.text); break;
      case "quoted": {
        const lim = limits();
        if (!me) { text = "Connect wallet"; ok = true; onclick = () => ctx.connect(); break; }
        if (balances.in !== null && balances.in !== undefined && lim.maxIn > balances.in) {
          text = `Insufficient ${st.tin.label} balance`;
          if (st.tin.slug === "test-usd" && ctx.faucetEl) hint.append(h("a", { href: "#faucet", onclick: (e) => { e.preventDefault(); ctx.faucetEl.scrollIntoView({ block: "center" }); } }, "Get test tUSD"), ctx.env.shellFaucet ? " from the faucet above." : " from the faucet below.");
          break;
        }
        ok = true;
        warn = quote.impact !== null && quote.impact >= IMPACT_HIGH;
        text = warn ? `Review swap (price impact ${fmtPct(quote.impact)})` : "Review swap";
        onclick = review;
        break;
      }
      default: break;
    }
    cta.textContent = text;
    cta.disabled = !ok;
    cta.classList.toggle("warn", warn);
    cta.onclick = onclick;
    if (state.kind !== "no-route" && st.tin && st.tin.native) hint.append(hint.childNodes.length ? " " : "", "Starknet fees are paid in STRK from the same balance as native STRK.");
  }

  async function review() {
    const q = quote, tin = st.tin, tout = st.tout, exactIn = st.exact === "in";
    const lim = limits();
    const { dlg, body, close } = modal("Review swap");
    body.append(loading("Checking allowances…"));
    let calls;
    try {
      const enc = exactIn ? V4.swapExactIn(q.route, q.amountIn, lim.minOut) : V4.swapExactOut(q.route, q.amountOut, lim.maxIn);
      const value = tin.native ? lim.maxIn : 0n;
      const exec = await store.router.getFunction("execute").populateTransaction(enc.commands, enc.inputs, deadline(ctx), ...(value ? [{ value }] : []));
      const what = exactIn ? `${fmtAmt(q.amountIn, tin)} ${tin.label} -> at least ${fmtAmt(lim.minOut, tout)} ${tout.label}` : `at most ${fmtAmt(lim.maxIn, tin)} ${tin.label} -> ${fmtAmt(q.amountOut, tout)} ${tout.label}`;
      calls = [...(await store.permit2Calls(tin, u.router.evm, "UniversalRouter", lim.maxIn, fmtAmt)),
        { to: exec.to, data: exec.data, value, label: `UniversalRouter.execute(V4_SWAP${enc.commands.length > 4 ? ", SWEEP" : ""}: ${what})` }];
    } catch (e) {
      body.replaceChildren(h("p", { class: "note err" }, `Could not prepare the swap: ${errText(e)}`));
      return;
    }
    const impactWarn = q.impact !== null && q.impact >= IMPACT_WARN;
    const go = h("button", { type: "button", class: "btn primary uni-cta" + (q.impact >= IMPACT_HIGH ? " warn" : "") }, q.impact >= IMPACT_HIGH ? "Swap anyway" : "Confirm swap");
    const rate = (Number(q.amountOut) / 10 ** tout.decimals) / (Number(q.amountIn) / 10 ** tin.decimals);
    const side = (lbl, v, t) => h("div", { class: "uni-rvside" }, h("div", { class: "uni-lbl" }, lbl),
      h("div", { class: "big" }, h("span", { class: "num" }, fmtAmt(v, t)), h("span", { class: "uni-cell" }, tokenIcon(t, 28), h("span", null, t.label))));
    const pathText = [tin.label, ...q.route.hops.map((hp) => (hp.zeroForOne ? hp.pool.t1 : hp.pool.t0).label)].join(" > ");
    body.replaceChildren(h("div", { class: "uni-review" },
      side("You pay", q.amountIn, tin),
      h("div", { class: "uni-rvarrow" }, icon(ARROW_DOWN)),
      side("You receive", q.amountOut, tout),
      h("dl", { class: "uni-dl uni-rvdl" },
        h("dt", null, "Rate"), h("dd", null, `1 ${tin.label} = ${fmtNum(rate)} ${tout.label}`),
        h("dt", null, "Price impact"), h("dd", { class: impactWarn ? (q.impact >= IMPACT_HIGH ? "uni-bad" : "uni-warn") : null }, q.impact === null ? "-" : fmtPct(q.impact)),
        h("dt", null, "Max slippage"), h("dd", null, slipText(ctx)),
        exactIn ? [h("dt", null, "Minimum received"), h("dd", null, `${fmtAmt(lim.minOut, tout)} ${tout.label}`)]
          : [h("dt", null, "Maximum sent"), h("dd", null, `${fmtAmt(lim.maxIn, tin)} ${tin.label}`)],
        h("dt", null, "Fee tier"), h("dd", null, q.route.hops.map((hp) => feeLabel(hp.pool.lpFee ?? hp.key.fee)).join(" + ")),
        h("dt", null, "Route"), h("dd", null, pathText),
        h("dt", null, "Deadline"), h("dd", null, `${ctx.settings.deadlineMin} min`)),
      impactWarn ? h("p", { class: q.impact >= IMPACT_HIGH ? "uni-bad sm" : "uni-warn sm" }, `This trade moves the pool price by ${fmtPct(q.impact)}. You get noticeably less than the current price.`) : null,
      h("details", { class: "uni-raw" }, h("summary", null, calls.length === 1 ? "1 wallet call" : `${calls.length} wallet calls, one transaction`),
        h("p", { class: "faint sm" }, calls.length === 1 ? "The wallet signs one transaction with this call:" : "The wallet signs one transaction; the calls run in this order and if one reverts, none applies."),
        h("ol", { class: "calls sm mono" }, calls.map((c) => h("li", null, c.label)))),
      go));
    go.addEventListener("click", async () => {
      close();
      const sent = [inAmt.value, outAmt.value];
      const rc = await submit(ctx, status, exactIn ? `Swap ${fmtAmt(q.amountIn, tin)} ${tin.label} for ${tout.label}` : `Swap ${tin.label} for ${fmtAmt(q.amountOut, tout)} ${tout.label}`, calls,
        { done: exactIn ? `You received about ${fmtAmt(q.amountOut, tout)} ${tout.label} (at least the minimum you set).` : `You received ${fmtAmt(q.amountOut, tout)} ${tout.label}.`,
          next: { label: "Earn fees: add liquidity", onclick: () => { location.hash = "#/positions/new"; } } });
      // Done: clear the amounts, as the original does after a swap lands,
      // unless a new amount was typed while the page read the chain again.
      if (rc && inAmt.value === sent[0] && outAmt.value === sent[1]) {
        inAmt.value = ""; outAmt.value = ""; st.typed = "";
        requote();
      }
    });
    void dlg;
  }

  ctx.onRefresh(() => { readBalances(); requote(); });
  init().catch((e) => setState({ kind: "error", text: errText(e) }));
}

export function slipText(ctx) {
  return `${(ctx.settings.slippageBps / 100).toFixed(2).replace(/0$/, "")}%${ctx.settings.auto ? " (auto)" : ""}`;
}

/// Slippage (auto 0.5% or custom, at most 50%) and the transaction deadline.
export function settingsPanel(ctx, onchange) {
  const s = ctx.settings;
  const auto = h("button", { type: "button", "aria-pressed": String(s.auto) }, "Auto");
  const custom = h("button", { type: "button", "aria-pressed": String(!s.auto) }, "Custom");
  const pct = h("input", { type: "text", inputmode: "decimal", value: s.auto ? "" : String(s.slippageBps / 100), placeholder: "0.50", "aria-label": "Max slippage in percent" });
  const dl = h("input", { type: "text", inputmode: "numeric", value: String(s.deadlineMin), "aria-label": "Transaction deadline in minutes" });
  const note = h("span", { class: "faint sm" });
  const apply = () => {
    note.textContent = "";
    auto.setAttribute("aria-pressed", String(s.auto));
    custom.setAttribute("aria-pressed", String(!s.auto));
    onchange();
  };
  auto.addEventListener("click", () => { s.auto = true; s.slippageBps = 50; pct.value = ""; apply(); });
  custom.addEventListener("click", () => { pct.focus(); });
  pct.addEventListener("input", () => {
    const v = Number(pct.value);
    if (!pct.value.trim()) { s.auto = true; s.slippageBps = 50; return apply(); }
    if (!(v > 0 && v <= 50)) { note.textContent = "Enter a slippage above 0 and at most 50%."; return; }
    s.auto = false;
    s.slippageBps = Math.round(v * 100);
    apply();
    if (v > 5) note.textContent = "High slippage: the trade may execute at a much worse price.";
  });
  dl.addEventListener("input", () => {
    const v = Number(dl.value);
    if (!(Number.isInteger(v) && v >= 1 && v <= 4320)) { note.textContent = "Deadline: whole minutes from 1 to 4320."; return; }
    s.deadlineMin = v;
    apply();
  });
  return h("div", { class: "uni-settings", hidden: true },
    h("div", { class: "uni-inline" }, h("span", { style: "flex:1" }, "Max slippage"), h("span", { class: "uni-seg" }, auto, custom), pct, "%"),
    h("div", { class: "uni-inline" }, h("span", { style: "flex:1" }, "Transaction deadline"), dl, "minutes"),
    note);
}

export { getAddress };
