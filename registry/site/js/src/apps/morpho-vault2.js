// The Morpho Vault V2 page (#vault/<address> for a vault VaultV2Factory
// created): deposits, what can be withdrawn now, share price, APY from the
// allocations, your position, the allocation per market with its caps, the
// adapters, timelocked actions waiting to be executed, roles and fees; and
// deposit / withdraw / redeem, each one wallet transaction:
//   Deposit:  [asset.approve(vault)], vault.deposit(assets, you)
//   Withdraw: vault.withdraw(assets, you, you), or vault.redeem(all shares) for everything
//   Redeem:   vault.redeem(shares, you, you)
// EIP-2612 permit needs an Ethereum signature: the app approves instead.
// Also the Earn rows of Vault V2 vaults (v2Rows).

import { ZeroAddress } from "ethers";
import { h, account, fmt, parseAmount, panel, runBatch, callOf, approveCalls, addrView, duration, connectButton, help, errText, short } from "./common.js";
import { pct, amt, lltvPct, marketName } from "./morpho-data.js";
import { stats, modeCard, amountField, preview, linkRow, table, actionForm, mtiles, skel, empty, tokenMark, pairMarks } from "./morpho-ui.js";
import { V2_IFACE, v2Name, yearlyFee, describe, WAD } from "./morpho-v2.js";
import { side } from "./morpho.js";

const lc = (a) => String(a || "").toLowerCase();
/// A cap in words: 0 is closed, the uint128 maximum is unlimited.
export const capText = (cap, tok) => (cap === 0n ? "0 (closed)" : cap >= (1n << 128n) - 1n ? "unlimited" : amt(cap, tok));
export const relText = (rel) => (rel >= WAD ? "100%" : `${fmt(BigInt(rel) * 100n, 18, 2)}%`);
/// Your roles on a vault: ["owner", "curator", "allocator"] (those you hold).
export function rolesOf(v, me) {
  if (!me) return [];
  return [lc(v.owner) === lc(me) && "owner", lc(v.curator) === lc(me) && "curator", v.allocators.some((a) => lc(a) === lc(me)) && "allocator"].filter(Boolean);
}
/// The names the pending list and the wallet list use for a vault's addresses.
export function namesOf(v) {
  const n = { [lc(v.asset.address)]: v.asset.symbol };
  for (const a of v.adapters) n[lc(a.address)] = a.isMarket ? `market adapter ${short(a.address)}` : `adapter ${short(a.address)}`;
  for (const m of v.markets) if (m.mk && m.mk.coll) n[lc(m.mk.coll.address)] = m.mk.coll.symbol;
  return n;
}
export const describeOf = (v, store) => (data) => describe(data, { names: namesOf(v), tok: v.asset, mkName: (mp) => {
  const m = v.markets.find((x) => lc(x.mp.collateralToken) === lc(mp.collateralToken) && BigInt(x.mp.lltv) === BigInt(mp.lltv) && lc(x.mp.oracle) === lc(mp.oracle));
  return m && m.mk ? `${marketName(m.mk)} (LLTV ${lltvPct(m.mk.mp.lltv)})` : short(mp.collateralToken);
} });

/// When a timelocked action can run, in words.
export const whenText = (at, now) => (at <= now ? "now" : `in ${duration(at - now)}`);
export const dateOf = (sec) => new Date(Number(sec) * 1000).toISOString().slice(0, 16).replace("T", " ") + " UTC";

// ---------------------------------------------------------------- Earn rows

/// The Earn table rows of the Vault V2 vaults: [{ v, row }] (unreadable ones as an error row).
export async function v2Rows(ctx, me, fresh) {
  const { env, v2 } = ctx;
  if (!v2 || !v2.factory) return [];
  let list;
  try {
    list = await v2.list(fresh);
  } catch (e) {
    return [{ err: e, row: h("tr", null, h("td", { class: "cname" }, "Vault V2"), h("td", { colspan: "6" }, h("span", { class: "note err" }, `Could not read CreateVaultV2 logs: ${errText(e)}`))) }];
  }
  return Promise.all(list.map(async (c) => {
    try {
      const v = await v2.vault(c.address, fresh);
      const shares = me ? await v.contract.balanceOf(me).catch(() => null) : null;
      const mine = shares === null ? null : shares === 0n ? 0n : await v.contract.convertToAssets(shares).catch(() => null);
      const href = `#vault/${lc(v.address)}`;
      const marks = h("span", { class: "mmarks" }, v.collaterals.map((t) => h("span", { class: "mtok" }, tokenMark(t, 18), h("span", null, t.symbol))));
      return { v, mine, row: linkRow(href, [
        h("td", { class: "cname" }, h("a", { class: "mname", href }, tokenMark(v.asset, 28), h("span", null, h("b", null, v2Name(v), " ", h("span", { class: "mchip mv2" }, "V2")), h("span", { class: "faint sm" }, v.symbol || short(v.address))))),
        h("td", null, amt(v.totalAssets, v.asset)),
        h("td", null, amt(v.liquidity, v.asset)),
        h("td", null, v.curator === ZeroAddress ? h("span", { class: "faint" }, "none") : addrView(env, v.curator, "curator address")),
        h("td", null, v.collaterals.length ? marks : h("span", { class: "faint" }, "no market yet")),
        h("td", null, v.apy === null ? h("span", { class: "faint", title: "The vault holds nothing yet" }, "-") : h("b", null, pct(v.apy))),
        h("td", null, !me ? h("span", { class: "faint" }, "-") : mine === null ? h("span", { class: "faint" }, "unavailable") : mine === 0n ? h("span", { class: "faint" }, "0") : h("b", null, amt(mine, v.asset))),
      ]) };
    } catch (e) {
      return { err: e, row: h("tr", null, h("td", { class: "cname" }, `Vault V2 ${short(c.address)}`), h("td", { colspan: "6" }, h("span", { class: "note err" }, `Could not read the vault: ${errText(e, V2_IFACE)}`))) };
    }
  }));
}

// ---------------------------------------------------------------- the vault page

export async function vault2View(ctx, el, addr, fresh) {
  const { env, v2, store } = ctx;
  el.append(skel(3, "Reading the vault"));
  const v = await v2.vault(addr, fresh);
  const me = account(env);
  const tok = v.asset;
  const shareTok = { decimals: v.decimals, symbol: v.symbol || "shares" };
  const [shares, assetBal] = await Promise.all([
    me ? v.contract.balanceOf(me) : 0n,
    me ? tok.contract.balanceOf(me).catch(() => null) : null,
  ]);
  const mine = shares > 0n ? await v.contract.convertToAssets(shares) : 0n;
  const now = store.now ?? (await store.clock());
  const roles = rolesOf(v, me);
  const name = v2Name(v);

  const head = h("div", { class: "mtitle" },
    h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#earn" }, "Earn"), " / ", name),
    h("div", { class: "mhrow" }, tokenMark({ symbol: v.symbol || tok.symbol, address: v.address }, 32), h("h2", null, name), v.symbol ? h("span", { class: "mchip" }, v.symbol) : null,
      h("span", { class: "mchip mv2" }, "Vault V2", help("vault-v2")),
      roles.length ? [h("span", { class: "grow" }), h("a", { class: "btn sm", href: `#curate/${lc(v.address)}` }, `Manage (${roles.join(", ")})`)] : null),
    h("p", { class: "muted sm" }, `A Morpho Vault V2: deposits of ${tok.symbol} are allocated by its allocators to Morpho Blue markets through adapters, within the caps its curator sets. `
      + (v.liquidityMarket ? `New deposits go to ${v.liquidityMarket.mk ? marketName(v.liquidityMarket.mk) : "the liquidity market"} straight away.` : "New deposits stay idle until an allocator allocates them.")));
  const price = v.totalSupply > 0n || v.sharePrice > 0n ? `1 ${shareTok.symbol} = ${amt(v.sharePrice, tok, 6)}` : "-";
  const top = stats([
    ["Total deposits", amt(v.totalAssets, tok)],
    ["Liquidity", amt(v.liquidity, tok), "What can be withdrawn now: idle assets, plus what the liquidity market can pay out"],
    ["Net APY", v.apy === null ? (v.firstApy === null ? "-" : pct(v.firstApy)) : pct(v.apy),
      v.apy === null ? "The vault holds nothing yet: the APY of its liquidity market, less the fees" : "Supply APY of the markets weighted by the vault's assets in each (idle assets earn nothing), less the performance and management fees"],
    ["Share price", price],
  ]);

  // ---- your position
  const posPanel = panel("Your position", !me ? empty("Connect a wallet to see your position.", connectButton())
    : mtiles([
      ["Deposit", h("b", null, amt(mine, tok, 6))],
      ["Shares", amt(shares, shareTok, 6)],
      ["Yearly earnings at this APY", v.apy === null || mine === 0n ? "-" : amt(BigInt(Math.floor(Number(mine) * v.apy)), tok, 4)],
      ["Wallet", assetBal === null ? "unavailable" : amt(assetBal, tok, 4)],
    ]));

  // ---- allocation per market, plus idle
  const total = v.totalAssets;
  const share = (a) => (total > 0n ? pct(Number((a * 1000000n) / total) / 1e6) : "-");
  const mrows = v.markets.map((m) => {
    const cells = [
      h("td", { class: "cname" }, m.mk ? h("a", { class: "mname", href: `#market/${m.mkId}` }, pairMarks(m.mk.coll, m.mk.loan, 24),
        h("span", null, h("b", null, marketName(m.mk)), h("span", { class: "faint sm" }, `LLTV ${lltvPct(m.mk.mp.lltv)}`), v.liquidityMarket === m ? h("span", { class: "faint sm" }, "liquidity market") : null))
        : h("span", { class: "mono" }, short(m.mkId))),
      h("td", null, amt(m.assets, tok)),
      h("td", null, share(m.assets)),
      h("td", null, capText(m.absoluteCap, tok)),
      h("td", null, relText(m.relativeCap)),
      h("td", null, m.mk ? pct(m.mk.supplyApy) : "-"),
      h("td", null, m.mk ? pct(m.mk.util) : "-"),
    ];
    return m.mk ? linkRow(`#market/${m.mkId}`, cells) : h("tr", null, cells);
  });
  if (v.idle !== null) {
    mrows.push(h("tr", null, h("td", { class: "cname" }, h("span", { class: "mname" }, tokenMark(tok, 24), h("span", null, h("b", null, `Idle ${tok.symbol}`), h("span", { class: "faint sm" }, "held by the vault, not lent")))),
      h("td", null, amt(v.idle, tok)), h("td", null, share(v.idle)), h("td", null, "-"), h("td", null, "-"), h("td", null, pct(0)), h("td", null, "-")));
  }
  const alloc = v.markets.length
    ? table(["Market", "Allocation", "Share", "Absolute cap", "Relative cap", "Supply APY", "Utilization"], mrows, [1, 2, 3, 4, 5, 6], { 4: "lo-md", 6: "lo-md" })
    : h("div", null, empty("No market has a cap yet. The curator adds an adapter and sets caps for a market (each waits out its timelock); then an allocator allocates deposits to it."),
      v.idle !== null && v.idle > 0n ? h("p", { class: "muted sm" }, `Idle: ${amt(v.idle, tok)}.`) : null);

  // ---- adapters
  const capById = new Map(v.caps.map((c) => [lc(c.id), c]));
  const adapters = v.adapters.length ? panel("Adapters", table(["Adapter", "Kind", "Assets", "Absolute cap", "Relative cap"], v.adapters.map((a) => {
    const c = a.adapterId ? capById.get(lc(a.adapterId)) : null;
    return h("tr", null,
      h("td", { class: "cname" }, addrView(env, a.address, "adapter address")),
      h("td", null, a.isMarket ? "Morpho Market V1 adapter" : "other"),
      h("td", null, a.realAssets === null ? "-" : amt(a.realAssets, tok)),
      h("td", null, c ? capText(c.absoluteCap, tok) : "0 (closed)"),
      h("td", null, c ? relText(c.relativeCap) : "0%"));
  }), [2, 3, 4])) : null;

  // ---- pending timelocked actions
  const say = describeOf(v, store);
  const pending = v.pending.length ? panel("Pending actions", h("p", { class: "muted sm" }, "Changes the curator submitted. Each can be executed once its timelock has passed; until then the curator or a sentinel can revoke it."),
    table(["Action", "Executable at", "Status"], v.pending.map((p) => h("tr", null,
      h("td", { class: "wide" }, say(p.data)),
      h("td", null, dateOf(p.executableAt)),
      h("td", null, p.ready ? h("span", { class: "pill ok" }, "ready") : h("span", { class: "pill pending" }, whenText(p.executableAt, now))))), [])) : null;

  const details = panel("Vault details", mtiles([
    ["Vault", addrView(env, v.address, "vault address")],
    ["Asset", h("span", null, `${tok.symbol} `, addrView(env, tok.address, "asset address"))],
    ["Owner", addrView(env, v.owner, "owner address")],
    ["Curator", v.curator === ZeroAddress ? "none" : addrView(env, v.curator, "curator address")],
    ["Allocators", v.allocators.length ? h("span", { class: "mlist" }, v.allocators.map((a) => addrView(env, a, "allocator address"))) : "none"],
    ["Liquidity market", v.liquidityMarket && v.liquidityMarket.mk ? marketName(v.liquidityMarket.mk) : "none"],
    ["Performance fee", `${fmt(BigInt(v.performanceFee) * 100n, 18, 2)}%`],
    ["Management fee", `${(yearlyFee(v.managementFee) * 100).toFixed(2)}% a year`],
    ["Total shares", amt(v.totalSupply, shareTok)],
  ]));

  // ---- actions
  const noWallet = !me;
  const parse = (f, d = tok.decimals) => { try { return f.el.value.trim() ? parseAmount(f.el.value, d) : 0n; } catch (e) { return null; } };
  const send = async (label, calls, opts) => {
    const rc = await runBatch(env, ctx.out, label, calls, V2_IFACE, opts);
    if (rc) ctx.render(true);
  };
  // Room left under the absolute caps of the liquidity market's three ids.
  const room = (() => {
    const m = v.liquidityMarket;
    if (!m) return null;
    const ids = [m, ...v.caps.filter((c) => (c.what.kind === "adapter" && lc(c.what.adapter) === lc(m.adapter)) || (c.what.kind === "collateral" && lc(c.what.token) === lc(m.mp.collateralToken)))];
    let r = null;
    for (const c of ids) { const left = c.absoluteCap > c.allocation ? c.absoluteCap - c.allocation : 0n; r = r === null || left < r ? left : r; }
    return r;
  })();
  const where = v.liquidityMarket && v.liquidityMarket.mk ? `supplied to ${marketName(v.liquidityMarket.mk)}` : "held idle until an allocator allocates it";

  const fd = amountField("Deposit", tok, async () => (assetBal !== null && room !== null && room < assetBal ? room : assetBal), assetBal === null ? "" : `Wallet: ${amt(assetBal, tok, 6)}`);
  const deposit = () => {
    const f = actionForm({
      fields: [fd], noWallet, errOf: (e) => errText(e, V2_IFACE),
      render: async () => {
        const a = parse(fd);
        if (a === null) return { label: "Deposit", block: "Enter a number, like 1.5." };
        let block = a === 0n ? true : null;
        if (!block && assetBal !== null && a > assetBal) block = `You have ${amt(assetBal, tok, 6)}.`;
        if (!block && room !== null && a > room) block = `The liquidity market takes at most ${amt(room, tok)} more (the vault's caps on it).`;
        const get = a > 0n ? await v.contract.previewDeposit(a) : 0n;
        const apy = v.apy ?? v.firstApy;
        return {
          preview: preview([
            ["You receive", amt(get, shareTok, 6)],
            ["Your deposit", amt(mine, tok, 6), amt(mine + a, tok, 6)],
            ["Net APY", pct(apy)],
            ["Goes to", where],
          ]),
          label: "Deposit", block,
        };
      },
      submit: async () => {
        const a = await fd.get();
        await send(`deposit ${amt(a, tok, 6)} into ${name}`, [...(await approveCalls(env, tok, v.address, a, v.symbol || "vault")),
          await callOf(v.contract, "deposit", [a, me], `${v.symbol || "vault"}.deposit(${fmt(a, tok.decimals)} ${tok.symbol}, you)`)],
        { done: `Deposited ${amt(a, tok, 6)}.`, next: { label: "See your position", onclick: () => document.querySelector(".mmain .apanel")?.scrollIntoView({ block: "start" }) } });
      },
    });
    f.append(h("p", { class: "faint sm mpermit" }, "One transaction: approve, then deposit. ", h("span", { class: "termw" }, "Permit", " ", help("permit")),
      " is not offered: it needs an Ethereum signature, which a Starknet account cannot make."));
    return f;
  };

  const fw = amountField("Withdraw", tok, async () => (mine < v.liquidity ? mine : v.liquidity), me ? `Deposit: ${amt(mine, tok, 6)} · withdrawable now ${amt(mine < v.liquidity ? mine : v.liquidity, tok, 6)}` : "");
  const withdraw = () => actionForm({
    fields: [fw], noWallet, errOf: (e) => errText(e, V2_IFACE),
    render: async () => {
      const a = parse(fw);
      if (a === null) return { label: "Withdraw", block: "Enter a number, like 1.5." };
      let block = a === 0n ? true : null;
      if (!block && a > mine) block = `Your deposit is ${amt(mine, tok, 6)}.`;
      if (!block && a > v.liquidity) block = `${amt(v.liquidity, tok, 6)} can be withdrawn now: the rest is allocated to markets, and an allocator has to deallocate it first.`;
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
      const all = a >= mine && shares > 0n;
      await send(all ? `withdraw all (${amt(mine, tok, 6)}) from ${name}` : `withdraw ${amt(a, tok, 6)} from ${name}`, [all
        ? await callOf(v.contract, "redeem", [shares, me, me], `${v.symbol || "vault"}.redeem(${fmt(shares, v.decimals)} ${shareTok.symbol}, you, you)`)
        : await callOf(v.contract, "withdraw", [a, me, me], `${v.symbol || "vault"}.withdraw(${fmt(a, tok.decimals)} ${tok.symbol}, you, you)`)], { done: `Withdrew ${amt(a, tok, 6)} to your wallet.` });
    },
  });

  const fr = amountField("Redeem", shareTok, async () => shares, me ? `Shares: ${amt(shares, shareTok, 6)}` : "");
  const redeem = () => actionForm({
    fields: [fr], noWallet, errOf: (e) => errText(e, V2_IFACE),
    render: async () => {
      const s = parse(fr, v.decimals);
      if (s === null) return { label: "Redeem", block: "Enter a number, like 1.5." };
      let block = s === 0n ? true : null;
      if (!block && s > shares) block = `You hold ${amt(shares, shareTok, 6)}.`;
      const get = s > 0n ? await v.contract.previewRedeem(s) : 0n;
      if (!block && get > v.liquidity) block = `Those shares are worth ${amt(get, tok, 6)}; ${amt(v.liquidity, tok, 6)} can be withdrawn now.`;
      return { preview: preview([["You receive", amt(get, tok, 6)], ["Your shares", amt(shares, shareTok, 6), amt(s > shares ? 0n : shares - s, shareTok, 6)]]), label: "Redeem", block };
    },
    submit: async () => {
      const s = await fr.get();
      await send(`redeem ${amt(s, shareTok, 6)} from ${name}`, [await callOf(v.contract, "redeem", [s, me, me], `${v.symbol || "vault"}.redeem(${fmt(s, v.decimals)} ${shareTok.symbol}, you, you)`)],
        { done: `Redeemed ${amt(s, shareTok, 6)}.` });
    },
  });

  const modeKey = `vault2:${lc(v.address)}`;
  ctx.modes ||= {};
  const card = modeCard([["deposit", "Deposit", deposit], ["withdraw", "Withdraw", withdraw], ["redeem", "Redeem", redeem]], ctx.modes[modeKey]);
  card.card.addEventListener("click", (e) => { const b = e.target.closest("[data-mode]"); if (b) ctx.modes[modeKey] = b.dataset.mode; });

  el.replaceChildren(head, top, h("div", { class: "mgrid" },
    h("div", { class: "mmain" }, posPanel, panel("Market allocation", alloc), adapters, pending, details),
    side(ctx, card.card)));
}

