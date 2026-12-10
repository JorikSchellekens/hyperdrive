// The MetaMorpho vault page: deposits, liquidity and APY (from the markets
// the vault supplies to), your position, the market allocation with caps,
// caps waiting out the timelock, and deposit / withdraw, each one wallet
// transaction:
//   Deposit:  [asset.approve(vault)], vault.deposit(assets, you)
//   Withdraw: vault.withdraw(assets, you, you), or vault.redeem(all shares) for everything

import { Interface, ZeroAddress } from "ethers";
import { h, account, fmt, parseAmount, panel, runBatch, callOf, approveCalls, errText, addrView, duration } from "./common.js";
import { META_ABI, pct, amt, lltvPct, marketName } from "./morpho-data.js";
import { stats, modeCard, amountField, preview, linkRow, table, actionForm, mtiles, skel, empty, connect, tokenMark, pairMarks } from "./morpho-ui.js";
import { side } from "./morpho.js";

const IFACE = new Interface(META_ABI);

export async function vaultView(ctx, el, addr, fresh) {
  const { env, store } = ctx;
  el.append(skel(3, "Reading the vault"));
  const v = await store.vault(addr, fresh);
  const me = account(env);
  const tok = v.asset;
  const shareTok = { decimals: v.decimals, symbol: v.symbol };
  const [shares, assetBal, maxW, maxD] = await Promise.all([
    me ? v.contract.balanceOf(me) : 0n,
    me ? tok.contract.balanceOf(me).catch(() => null) : null,
    me ? v.contract.maxWithdraw(me) : 0n,
    v.contract.maxDeposit(me || ZeroAddress).catch(() => null),
  ]);
  const mine = shares > 0n ? await v.contract.convertToAssets(shares) : 0n;
  const now = store.now;

  const head = h("div", { class: "mtitle" },
    h("nav", { class: "crumbs sm" }, h("a", { href: "#earn" }, "Earn"), " / ", v.name),
    h("div", { class: "mhrow" }, tokenMark({ symbol: v.symbol, address: v.address }, 32), h("h2", null, v.name), h("span", { class: "mchip" }, v.symbol)),
    h("p", { class: "muted sm" }, `A MetaMorpho vault: deposits of ${tok.symbol} are lent to the Morpho Blue markets in Market allocation, up to each market's cap.`));
  const top = stats([
    ["Total deposits", amt(v.totalAssets, tok)],
    ["Liquidity", amt(v.liquidity, tok), "What can be withdrawn now: the vault's supply in each market, up to that market's unborrowed assets"],
    ["APY", v.apy === null ? (v.firstApy === null ? "-" : pct(v.firstApy * (1 - Number(v.fee) / 1e18))) : pct(v.apy),
      v.apy === null ? "The vault holds nothing yet: the APY of the first market in its supply queue, less the fee" : "Weighted supply APY of the vault's markets, less the performance fee"],
    ["Performance fee", `${fmt(BigInt(v.fee) * 100n, 18, 2)}%`],
  ]);

  // ---- your position
  const posPanel = panel("Your position", !me ? empty("Connect a wallet to see your position.", h("button", { type: "button", class: "btn primary sm", onclick: connect }, "Connect wallet"))
    : mtiles([
      ["Deposit", h("b", null, amt(mine, tok, 6))],
      ["Shares", amt(shares, shareTok, 6)],
      ["Yearly earnings at this APY", v.apy === null || mine === 0n ? "-" : amt(earn(mine, v.apy), tok, 4)],
      ["Wallet", assetBal === null ? "unavailable" : amt(assetBal, tok, 4)],
    ]));

  // ---- allocation
  const alloc = v.queue.length
    ? table(["Market", "Allocation", "Share", "Supply cap", "Supply APY", "Utilization"], v.queue.map((q) => {
      const cells = [
        h("td", { class: "cname" }, h(q.mk.idle ? "span" : "a", { class: "mname", href: q.mk.idle ? null : `#market/${q.id}` }, q.mk.idle ? tokenMark(q.mk.loan, 24) : pairMarks(q.mk.coll, q.mk.loan, 24),
          h("span", null, h("b", null, marketName(q.mk)), q.mk.idle ? h("span", { class: "faint sm" }, "held, not lent") : h("span", { class: "faint sm" }, `LLTV ${lltvPct(q.mk.mp.lltv)}`),
            q.inSupplyQueue ? null : h("span", { class: "faint sm" }, "not in the supply queue")))),
        h("td", null, amt(q.assets, tok)),
        h("td", null, v.totalAssets > 0n ? pct(Number((q.assets * 1000000n) / v.totalAssets) / 1e6) : "-"),
        h("td", null, q.cap === 0n ? "0 (closed)" : q.cap >= (1n << 184n) - 1n ? "unlimited" : amt(q.cap, tok)),
        h("td", null, pct(q.mk.supplyApy)),
        h("td", null, pct(q.mk.util)),
      ];
      return q.mk.idle ? h("tr", null, cells) : linkRow(`#market/${q.id}`, cells);
    }), [1, 2, 3, 4, 5])
    : empty("No market enabled yet. The curator submits a cap for a market, waits out the timelock, then accepts it and adds the market to the supply queue.");
  const pending = v.pending.length ? panel("Caps waiting out the timelock", table(["Market", "New cap", "Can be accepted"], v.pending.map((p) => h("tr", null,
    h("td", { class: "cname" }, p.mk ? h("a", { href: `#market/${p.id}` }, marketName(p.mk)) : h("span", { class: "mono" }, p.id.slice(0, 10))),
    h("td", null, amt(p.cap, tok)),
    h("td", null, p.validAt <= now ? "now (acceptCap)" : `in ${duration(p.validAt - now)}`),
  )), [1])) : null;
  const details = panel("Vault details", mtiles([
    ["Vault", addrView(env, v.address, "vault address")],
    ["Asset", h("span", null, `${tok.symbol} `, addrView(env, tok.address, "asset address"))],
    ["Curator", v.curator === ZeroAddress ? "none" : addrView(env, v.curator, "curator address")],
    ["Owner", addrView(env, v.owner, "owner address")],
    ["Guardian", v.guardian === ZeroAddress ? "none" : addrView(env, v.guardian, "guardian address")],
    ["Timelock", duration(v.timelock)],
    ["Total shares", amt(v.totalSupply, shareTok)],
    ["Value of 1 share", v.totalSupply > 0n ? amt((v.totalAssets * 10n ** BigInt(v.decimals)) / v.totalSupply, tok, 6) : "-"],
  ]));

  // ---- actions
  const noWallet = !me;
  const parse = (f) => { try { return f.el.value.trim() ? parseAmount(f.el.value, tok.decimals) : 0n; } catch (e) { return null; } };
  const send = async (label, calls) => {
    const rc = await runBatch(env, ctx.out, label, calls, IFACE);
    if (rc) ctx.render(true);
  };
  const closed = maxD === 0n ? (v.supplyQueue.length ? "Deposits are closed: every market in the supply queue is at its cap." : "Deposits are not open yet: the curator has not put a market in the supply queue. Market allocation lists the markets the vault can lend to.") : null;

  const fd = amountField("Deposit", tok, async () => (assetBal !== null && maxD !== null && maxD < assetBal ? maxD : assetBal),
    assetBal === null ? "" : `Wallet: ${amt(assetBal, tok, 6)}`);
  const deposit = () => actionForm({
    fields: [fd], noWallet, errOf: (e) => errText(e, IFACE),
    render: async () => {
      const a = parse(fd);
      if (a === null) return { label: "Deposit", block: "Enter a number, like 1.5." };
      // Closed: the notice above the card says why, once; the button only says so.
      if (closed) return { label: v.supplyQueue.length ? "Deposits closed" : "Deposits not open yet", block: true, keep: true };
      let block = a === 0n ? true : null;
      if (!block && assetBal !== null && a > assetBal) block = `You have ${amt(assetBal, tok, 6)}.`;
      if (!block && maxD !== null && a > maxD) block = `The vault takes at most ${amt(maxD, tok)} more (the caps of its markets).`;
      const get = a > 0n ? await v.contract.previewDeposit(a) : 0n;
      const apy = v.apy ?? v.firstApy;
      return {
        preview: preview([
          ["You receive", amt(get, shareTok, 6)],
          ["Your deposit", amt(mine, tok, 6), amt(mine + a, tok, 6)],
          ["APY", pct(apy)],
          ["Yearly earnings at this APY", apy === null ? "-" : amt(earn(mine + a, apy), tok, 4)],
        ]),
        label: "Deposit", block,
      };
    },
    submit: async () => {
      const a = await fd.get();
      await send(`deposit ${amt(a, tok, 6)} into ${v.symbol}`, [...(await approveCalls(env, tok, v.address, a, v.symbol)),
        await callOf(v.contract, "deposit", [a, me], `${v.symbol}.deposit(${fmt(a, tok.decimals)} ${tok.symbol}, you)`)]);
    },
  });

  const fw = amountField("Withdraw", tok, async () => maxW, me ? `Deposit: ${amt(mine, tok, 6)} · withdrawable now ${amt(maxW, tok, 6)}` : "");
  const withdraw = () => actionForm({
    fields: [fw], noWallet, errOf: (e) => errText(e, IFACE),
    render: async () => {
      const a = parse(fw);
      if (a === null) return { label: "Withdraw", block: "Enter a number, like 1.5." };
      let block = a === 0n ? true : null;
      if (!block && a > mine) block = `Your deposit is ${amt(mine, tok, 6)}.`;
      if (!block && a > maxW) block = `${amt(maxW, tok, 6)} can be withdrawn now: the rest is lent out in the vault's markets.`;
      const burn = a > 0n && !block ? await v.contract.previewWithdraw(a) : null;
      return {
        preview: preview([
          ["Your deposit", amt(mine, tok, 6), amt(a > mine ? 0n : mine - a, tok, 6)],
          burn === null ? null : ["Shares burned", amt(burn > shares ? shares : burn, shareTok, 6)],
        ]),
        label: "Withdraw", block,
      };
    },
    submit: async () => {
      const a = await fw.get();
      // Everything goes by shares (redeem), so no dust is left behind.
      const all = a >= mine && shares > 0n && maxW >= mine;
      await send(all ? `withdraw all (${amt(mine, tok, 6)}) from ${v.symbol}` : `withdraw ${amt(a, tok, 6)} from ${v.symbol}`, [all
        ? await callOf(v.contract, "redeem", [shares, me, me], `${v.symbol}.redeem(${fmt(shares, v.decimals)} ${v.symbol}, you, you)`)
        : await callOf(v.contract, "withdraw", [a, me, me], `${v.symbol}.withdraw(${fmt(a, tok.decimals)} ${tok.symbol}, you, you)`)]);
    },
  });

  const modeKey = `vault:${v.address.toLowerCase()}`;
  ctx.modes ||= {};
  const card = modeCard([["deposit", "Deposit", deposit], ["withdraw", "Withdraw", withdraw]], ctx.modes[modeKey]);
  card.card.addEventListener("click", (e) => { const b = e.target.closest("[data-mode]"); if (b) ctx.modes[modeKey] = b.dataset.mode; });
  const notice = closed ? h("p", { class: "mnotice", role: "status" }, closed) : null;

  el.replaceChildren(head, top, h("div", { class: "mgrid" },
    h("div", { class: "mmain" }, posPanel, panel("Market allocation", alloc), pending, details),
    side(ctx, notice, card.card)));
}

/// A year of earnings on `v` at `apy` (display only).
const earn = (v, apy) => BigInt(Math.floor(Number(v) * apy));
