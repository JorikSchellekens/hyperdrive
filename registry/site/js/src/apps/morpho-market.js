// The Morpho Blue market page: market stats, your position (collateral,
// loan, LTV against LLTV, health factor, liquidation price from the oracle),
// and four actions, each one wallet transaction with a preview of the
// position after it:
//   Borrow:   [collateral.approve], supplyCollateral, borrow (either part may be left out)
//   Repay:    [loan.approve], repay, withdrawCollateral (either part may be left out)
//   Supply:   [loan.approve], supply
//   Withdraw: withdraw (by shares when it is everything)

import { Interface } from "ethers";
import { h, account, fmt, parseAmount, panel, runBatch, callOf, approveCalls, errText, addrView, short, copyBtn, group, duration } from "./common.js";
import { MORPHO_ABI, pct, amt, lltvPct, marketName, priceText } from "./morpho-data.js";
import { health, liquidationPrice, maxWithdrawCollateral, maxBorrowable } from "./morpho-math.js";
import { stats, modeCard, amountField, preview, hfText, ltvBar, actionForm, mtiles, skel, empty, connect, pairMarks, tokenMark } from "./morpho-ui.js";
import { side } from "./morpho.js";

const IFACE = new Interface(MORPHO_ABI);
const ZERO = { supplyShares: 0n, borrowShares: 0n, collateral: 0n, supplied: 0n, borrowed: 0n };

export async function marketView(ctx, el, id, fresh) {
  const { env, store } = ctx;
  el.append(skel(3, "Reading the market"));
  const mk = await store.market(id, fresh);
  const me = account(env);
  const { loan, coll, mp } = mk;
  const [pos, loanBal, collBal] = me ? await Promise.all([
    store.position(mk, me),
    loan.contract.balanceOf(me).catch(() => null),
    coll ? coll.contract.balanceOf(me).catch(() => null) : null,
  ]) : [ZERO, null, null];
  const priceOk = mk.price !== null && mk.price > 0n;
  const name = marketName(mk);

  // ---- position numbers, now and after an action
  const posView = (c, b) => {
    const hl = priceOk ? health(c, mk.price, mp.lltv, b) : null;
    const lp = liquidationPrice(c, mp.lltv, b);
    return {
      hl, lp,
      ltv: hl ? hl.ltv : null,
      ltvText: hl ? (hl.ltv === null ? "0%" : hl.ltv === Infinity ? "no collateral" : pct(hl.ltv)) : "oracle unavailable",
      lpText: lp === null ? "-" : `${priceText(mk, lp, 4)} ${loan.symbol}`,
    };
  };
  const now = posView(pos.collateral, pos.borrowed);

  const head = h("div", { class: "mtitle" },
    h("nav", { class: "crumbs sm" }, h("a", { href: "#borrow" }, "Borrow"), " / ", name),
    h("div", { class: "mhrow" }, mk.idle ? tokenMark(loan, 32) : pairMarks(coll, loan, 32), h("h2", null, name), mk.idle ? null : h("span", { class: "mchip" }, `LLTV ${lltvPct(mp.lltv)}`)),
    mk.idle ? null : h("p", { class: "muted sm" }, `Supply ${coll.symbol} as collateral to borrow ${loan.symbol}, or lend ${loan.symbol} to borrowers. Oracle price: ${priceOk ? `1 ${coll.symbol} = ${priceText(mk, mk.price, 6)} ${loan.symbol}` : "unavailable"}.`));
  const top = stats([
    ["Total supplied", amt(mk.m.totalSupplyAssets, loan)],
    ["Total borrowed", amt(mk.m.totalBorrowAssets, loan)],
    ["Liquidity", amt(mk.liquidity, loan)],
    ["Utilization", pct(mk.util)],
    ["Supply APY", mk.supplyApy === null ? "IRM unavailable" : pct(mk.supplyApy)],
    ["Borrow APY", mk.borrowApy === null ? "IRM unavailable" : pct(mk.borrowApy)],
  ]);

  // ---- your position
  const posPanel = !me ? panel("Your position", empty("Connect a wallet to see your position.", h("button", { type: "button", class: "btn primary sm", onclick: connect }, "Connect wallet")))
    : panel("Your position",
      mk.idle ? null : h("div", { class: "mpos" },
        h("div", { class: "mltv" }, h("div", { class: "faint sm" }, "LTV"), h("b", null, now.ltvText), ltvBar(now.ltv, mp.lltv)),
        mtiles([
          ["Collateral", h("b", null, amt(pos.collateral, coll, 6))],
          ["Borrowed", h("b", null, amt(pos.borrowed, loan, 6))],
          ["Health factor", now.hl ? hfText(now.hl.factor) : "oracle unavailable"],
          ["Liquidation price", now.lp === null ? "-" : h("span", null, `1 ${coll.symbol} = ${now.lpText}`)],
          ["Price drop to liquidation", now.lp === null || !priceOk ? "-" : pct(Math.max(0, 1 - Number((now.lp * 1000000n) / mk.price) / 1e6))],
          ["Can still borrow", priceOk ? amt(maxBorrowable(pos.collateral, mk.price, mp.lltv, pos.borrowed, mk.m), loan) : "oracle unavailable"],
        ])),
      mtiles([
        ["Supplied (lending)", h("b", null, amt(pos.supplied, loan, 6))],
        ["Wallet", [loanBal === null ? null : amt(loanBal, loan, 4), coll && collBal !== null ? amt(collBal, coll, 4) : null].filter(Boolean).join(" · ") || "unavailable"],
      ]));

  // ---- market details
  const details = panel("Market details", mtiles([
    ["Market id", h("span", { class: "xaddr" }, h("span", { class: "mono", title: mk.id }, short(mk.id)), copyBtn(mk.id, "market id"))],
    ["Loan token", h("span", null, `${loan.symbol} `, addrView(env, mp.loanToken))],
    coll ? ["Collateral token", h("span", null, `${coll.symbol} `, addrView(env, mp.collateralToken))] : null,
    ["Oracle price", !priceOk ? "unavailable" : `1 ${coll.symbol} = ${priceText(mk, mk.price, 6)} ${loan.symbol}`],
    ["Oracle", addrView(env, mp.oracle)],
    ["Interest rate model", addrView(env, mp.irm)],
    ["LLTV", lltvPct(mp.lltv)],
    ["Market fee", `${fmt(BigInt(mk.m.fee) * 100n, 18, 2)}%`],
    ["Last on-chain accrual", store.now <= BigInt(mk.raw.lastUpdate) ? "in the latest block" : `${duration(store.now - BigInt(mk.raw.lastUpdate))} before the latest block; amounts here include the interest since`],
  ]));

  // ---- actions
  const tuple = mk.tuple;
  const mkt = `${coll ? coll.symbol : "idle"}/${loan.symbol}`;
  const send = async (label, calls) => {
    const rc = await runBatch(env, ctx.out, label, calls, IFACE);
    if (rc) ctx.render(true);
    return rc;
  };
  const parse = (f, dec) => { try { return f.el.value.trim() ? parseAmount(f.el.value, dec) : 0n; } catch (e) { return null; } };
  const balText = (v, tok, what = "Wallet") => (v === null || v === undefined ? "" : `${what}: ${amt(v, tok, 6)}`);
  const noWallet = !me;

  // A mode: fields, a live preview, a submit button with its own error line.
  const form = (fields, render, submit) => () => actionForm({ fields, render, submit, noWallet, errOf: (e) => errText(e, IFACE) });

  const after = (c, b) => posView(c < 0n ? 0n : c, b < 0n ? 0n : b);
  const posRows = (c, b) => {
    const n = after(c, b);
    return [
      ["Collateral", amt(pos.collateral, coll, 6), amt(c, coll, 6)],
      ["Loan", amt(pos.borrowed, loan, 6), amt(b, loan, 6)],
      ["LTV / LLTV", `${now.ltvText} / ${lltvPct(mp.lltv)}`, `${n.ltvText} / ${lltvPct(mp.lltv)}`],
      ["Health factor", now.hl ? hfText(now.hl.factor) : "-", n.hl ? hfText(n.hl.factor) : "-"],
      ["Liquidation price", now.lpText, n.lpText],
    ];
  };

  const modes = [];
  if (!mk.idle) {
    // Borrow: supply collateral and/or borrow.
    const fc = amountField("Supply collateral", coll, async () => collBal, balText(collBal, coll));
    const fb = amountField("Borrow", loan, async () => {
      const c = pos.collateral + (parse(fc, coll.decimals) || 0n);
      return priceOk ? maxBorrowable(c, mk.price, mp.lltv, pos.borrowed, mk.m) : null;
    }, priceOk ? `Market liquidity: ${amt(mk.liquidity, loan)}` : "Oracle unavailable: borrowing reverts");
    modes.push(["borrow", "Borrow", form([fc, fb], () => {
      const c = parse(fc, coll.decimals), b = parse(fb, loan.decimals);
      if (c === null || b === null) return { preview: preview([]), label: "Borrow", block: "Enter a number, like 1.5." };
      const nc = pos.collateral + c, nb = pos.borrowed + b;
      const n = after(nc, nb);
      const label = c > 0n && b > 0n ? "Supply collateral and borrow" : c > 0n ? "Supply collateral" : "Borrow";
      let block = c === 0n && b === 0n ? true : null;
      if (!block && collBal !== null && c > collBal) block = `You have ${amt(collBal, coll, 6)}.`;
      if (!block && b > 0n && !priceOk) block = "The oracle price is unavailable, so Morpho cannot check the position: a borrow reverts.";
      if (!block && b > mk.liquidity) block = `The market has ${amt(mk.liquidity, loan)} left to borrow.`;
      if (!block && b > 0n && n.hl && !n.hl.healthy) block = `That puts the LTV at ${n.ltvText}, above the LLTV of ${lltvPct(mp.lltv)}: Morpho reverts with "insufficient collateral". Add collateral or borrow less.`;
      return { preview: preview([...posRows(nc, nb), ["Borrow APY", pct(mk.borrowApy)]]), label, block };
    }, async () => {
      const c = await fc.opt(), b = await fb.opt();
      const calls = [];
      if (c > 0n) calls.push(...(await approveCalls(env, coll, store.morpho.target, c, "Morpho")),
        await callOf(store.morpho, "supplyCollateral", [tuple, c, me, "0x"], `Morpho.supplyCollateral(${mkt}, ${fmt(c, coll.decimals)} ${coll.symbol}, you, 0x)`));
      if (b > 0n) calls.push(await callOf(store.morpho, "borrow", [tuple, b, 0n, me, me], `Morpho.borrow(${mkt}, ${fmt(b, loan.decimals)} ${loan.symbol}, 0 shares, you, you)`));
      await send([c > 0n ? `supply ${amt(c, coll, 6)} collateral` : null, b > 0n ? `borrow ${amt(b, loan, 6)}` : null].filter(Boolean).join(" and "), calls);
    })]);

    // Repay: repay and/or withdraw collateral.
    const fr = amountField("Repay", loan, async () => (loanBal !== null && loanBal < pos.borrowed ? loanBal : pos.borrowed), `Debt: ${amt(pos.borrowed, loan, 6)}${loanBal === null ? "" : ` · ${balText(loanBal, loan)}`}`);
    const fw = amountField("Withdraw collateral", coll, async () => {
      const r = parse(fr, loan.decimals) || 0n;
      const nb = r >= pos.borrowed ? 0n : pos.borrowed - r;
      return priceOk ? maxWithdrawCollateral(pos.collateral, mk.price, mp.lltv, nb) : (nb === 0n ? pos.collateral : null);
    }, `Collateral: ${amt(pos.collateral, coll, 6)}`);
    modes.push(["repay", "Repay", form([fr, fw], () => {
      const r = parse(fr, loan.decimals), w = parse(fw, coll.decimals);
      if (r === null || w === null) return { preview: preview([]), label: "Repay", block: "Enter a number, like 1.5." };
      const rr = r > pos.borrowed ? pos.borrowed : r;
      const nb = pos.borrowed - rr, nc = pos.collateral - w;
      const n = after(nc, nb);
      const label = r > 0n && w > 0n ? "Repay and withdraw collateral" : w > 0n ? "Withdraw collateral" : "Repay";
      let block = r === 0n && w === 0n ? true : null;
      if (!block && r > 0n && pos.borrowed === 0n) block = "Nothing to repay in this market.";
      if (!block && loanBal !== null && rr > loanBal) block = `You have ${amt(loanBal, loan, 6)}.`;
      if (!block && w > pos.collateral) block = `Your collateral is ${amt(pos.collateral, coll, 6)}.`;
      if (!block && w > 0n && nb > 0n && !priceOk) block = "The oracle price is unavailable, so Morpho cannot check the position: withdrawing collateral against debt reverts.";
      if (!block && w > 0n && n.hl && !n.hl.healthy) block = `That puts the LTV at ${n.ltvText}, above the LLTV of ${lltvPct(mp.lltv)}: Morpho reverts with "insufficient collateral". Repay more or withdraw less.`;
      return { preview: preview(posRows(nc, nb)), label, block };
    }, async () => {
      const r = await fr.opt(), w = await fw.opt();
      const calls = [];
      let what = [];
      if (r > 0n) {
        // Repaying everything goes by shares, so no dust is left; interest
        // accrues until the transaction lands, so approve a little more.
        const all = r >= pos.borrowed;
        const need = all ? pos.borrowed + pos.borrowed / 1000n + 1n : r;
        calls.push(...(await approveCalls(env, loan, store.morpho.target, need, "Morpho")),
          await callOf(store.morpho, "repay", all ? [tuple, 0n, pos.borrowShares, me, "0x"] : [tuple, r, 0n, me, "0x"],
            all ? `Morpho.repay(${mkt}, 0, ${group(pos.borrowShares)} shares, you, 0x)` : `Morpho.repay(${mkt}, ${fmt(r, loan.decimals)} ${loan.symbol}, 0 shares, you, 0x)`));
        what.push(all ? `repay all (${amt(pos.borrowed, loan, 6)})` : `repay ${amt(r, loan, 6)}`);
      }
      if (w > 0n) {
        calls.push(await callOf(store.morpho, "withdrawCollateral", [tuple, w, me, me], `Morpho.withdrawCollateral(${mkt}, ${fmt(w, coll.decimals)} ${coll.symbol}, you, you)`));
        what.push(`withdraw ${amt(w, coll, 6)} collateral`);
      }
      await send(what.join(" and "), calls);
    })]);
  }

  // Supply (lend the loan token) and withdraw it.
  const fs = amountField("Supply", loan, async () => loanBal, balText(loanBal, loan));
  modes.push(["supply", "Supply", form([fs], () => {
    const v = parse(fs, loan.decimals);
    if (v === null) return { preview: preview([]), label: "Supply", block: "Enter a number, like 1.5." };
    let block = v === 0n ? true : null;
    if (!block && loanBal !== null && v > loanBal) block = `You have ${amt(loanBal, loan, 6)}.`;
    return {
      preview: preview([
        ["Your supply", amt(pos.supplied, loan, 6), amt(pos.supplied + v, loan, 6)],
        ["Supply APY", pct(mk.supplyApy)],
        ["Yearly earnings at this APY", mk.supplyApy === null ? "-" : amt(earn(pos.supplied + v, mk.supplyApy), loan, 4)],
      ]),
      label: "Supply", block,
    };
  }, async () => {
    const v = await fs.get();
    await send(`supply ${amt(v, loan, 6)}`, [...(await approveCalls(env, loan, store.morpho.target, v, "Morpho")),
      await callOf(store.morpho, "supply", [tuple, v, 0n, me, "0x"], `Morpho.supply(${mkt}, ${fmt(v, loan.decimals)} ${loan.symbol}, 0 shares, you, 0x)`)]);
  })]);

  const canWithdraw = pos.supplied < mk.liquidity ? pos.supplied : mk.liquidity;
  const fwd = amountField("Withdraw", loan, async () => canWithdraw, `Supplied: ${amt(pos.supplied, loan, 6)} · liquidity ${amt(mk.liquidity, loan)}`);
  modes.push(["withdraw", "Withdraw", form([fwd], () => {
    const v = parse(fwd, loan.decimals);
    if (v === null) return { preview: preview([]), label: "Withdraw", block: "Enter a number, like 1.5." };
    let block = v === 0n ? true : null;
    if (!block && v > pos.supplied) block = `You supplied ${amt(pos.supplied, loan, 6)}.`;
    if (!block && v > mk.liquidity) block = `The market has ${amt(mk.liquidity, loan)} not lent out; the rest is borrowed.`;
    return { preview: preview([["Your supply", amt(pos.supplied, loan, 6), amt(pos.supplied - (v > pos.supplied ? pos.supplied : v), loan, 6)], ["Market liquidity", amt(mk.liquidity, loan), amt(mk.liquidity - (v > mk.liquidity ? mk.liquidity : v), loan)]]), label: "Withdraw", block };
  }, async () => {
    const v = await fwd.get();
    // Withdrawing everything goes by shares, so no dust is left behind.
    const all = v >= pos.supplied && pos.supplyShares > 0n;
    await send(all ? `withdraw all (${amt(pos.supplied, loan, 6)})` : `withdraw ${amt(v, loan, 6)}`, [
      await callOf(store.morpho, "withdraw", all ? [tuple, 0n, pos.supplyShares, me, me] : [tuple, v, 0n, me, me],
        all ? `Morpho.withdraw(${mkt}, 0, ${group(pos.supplyShares)} shares, you, you)` : `Morpho.withdraw(${mkt}, ${fmt(v, loan.decimals)} ${loan.symbol}, 0 shares, you, you)`)]);
  })]);

  const modeKey = `market:${mk.id}`;
  const card = modeCard(modes, ctx.modes?.[modeKey]);
  ctx.modes ||= {};
  card.card.addEventListener("click", (e) => { const b = e.target.closest("[data-mode]"); if (b) ctx.modes[modeKey] = b.dataset.mode; });

  el.replaceChildren(head, top, h("div", { class: "mgrid" }, h("div", { class: "mmain" }, posPanel, details), side(ctx, card.card)));
}

/// A year of earnings on `v` at `apy` (display only).
const earn = (v, apy) => BigInt(Math.floor(Number(v) * apy));
