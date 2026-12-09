// Morpho app, laid out like Morpho's own: Earn (MetaMorpho vaults), Borrow
// (Morpho Blue markets), a market page (supply, withdraw, collateral,
// borrow, repay with previews of the position after the action), a vault
// page (deposit, withdraw) and a positions dashboard. Routes are the URL
// hash: #earn, #borrow, #dashboard, #market/<id>, #vault/<address>. Each
// action is one wallet transaction (approvals batched in front through
// wallet_sendCalls). Rates come from the markets' IRMs and state
// (morpho-math.js); balances, prices and positions from chain reads.

import { h, account, panel, input, errText, short, addrView } from "./common.js";
import { faucetPanel } from "./faucet.js";
import { Store, MORPHO_ABI, pct, amt, lltvPct, marketName, priceText } from "./morpho-data.js";
import { stats, linkRow, table, hfText } from "./morpho-ui.js";
import { health, liquidationPrice } from "./morpho-math.js";
import { marketView } from "./morpho-market.js";
import { vaultView } from "./morpho-vault.js";

export { MORPHO_ABI, marketId } from "./morpho-data.js";

export async function mount(box, env) {
  const store = new Store(env);
  const vaults = (env.cfg.vaults || []).filter((v) => v.evm);
  const out = h("div", { class: "txlist" });
  const ctx = { env, store, vaults, out, faucet: null, render: null };
  ctx.faucet = faucetPanel(env, out, () => ctx.render(true));
  const tabs = [["earn", "Earn"], ["borrow", "Borrow"], ["dashboard", "Dashboard"]];
  const nav = h("nav", { class: "xtabs mnav", "aria-label": "Morpho" }, tabs.map(([k, t]) => h("a", { href: `#${k}`, "data-tab": k }, t)));
  const view = h("div", { class: "mview" });
  const start = env.cfg.start || (vaults.length ? "earn" : "borrow");
  let shown = null;

  ctx.render = (fresh) => {
    const route = (location.hash.slice(1) || start).toLowerCase();
    const [name, arg] = route.split("/");
    const tab = name === "market" ? "borrow" : name === "vault" ? "earn" : name;
    for (const a of nav.children) a.setAttribute("aria-selected", String(a.dataset.tab === tab));
    const page = h("div", { class: "mpage" });
    const el = h("div");
    page.append(el);
    // List views get the faucet and the activity list under them; the market
    // and vault pages put them under their action card.
    if (name !== "market" && name !== "vault") page.append(h("div", { class: "grid2 mfoot" }, h("div", null, ctx.faucet), panel("Activity", ctx.out)));
    view.replaceChildren(page);
    if (shown !== route) window.scrollTo?.(0, 0);
    shown = route;
    const run = name === "earn" ? earnView(ctx, el, fresh)
      : name === "dashboard" ? dashboardView(ctx, el, fresh)
        : name === "market" && /^0x[0-9a-f]{64}$/.test(arg || "") ? marketView(ctx, el, arg, fresh)
          : name === "vault" && /^0x[0-9a-f]{40}$/.test(arg || "") ? vaultView(ctx, el, arg, fresh)
            : borrowView(ctx, el, fresh);
    run.catch((e) => el.replaceChildren(h("p", { class: "note err" }, errText(e, MORPHO_ABI))));
  };
  window.addEventListener("hashchange", () => ctx.render(false));
  env.onAccount(() => ctx.render(false));
  box.replaceChildren(nav, view);
  ctx.render(false);
}

/// The activity list (and the faucet) under an action card; moved, not copied, between views.
export function side(ctx, ...top) {
  return h("div", { class: "mside" }, ...top, ctx.faucet, panel("Activity", ctx.out));
}

const loading = (what) => h("p", { class: "faint mload" }, what);

// ---------------------------------------------------------------- Earn

async function earnView(ctx, el, fresh) {
  const { env, store, vaults } = ctx;
  el.append(h("div", { class: "mtitle" }, h("h2", null, "Earn"),
    h("p", { class: "muted sm" }, "Deposit into a MetaMorpho vault. The vault supplies deposits to the Morpho Blue markets its curator enables, up to each market's cap; its APY is the supply APY of those markets weighted by the vault's assets in each, less the vault's performance fee.")));
  if (!vaults.length) {
    el.append(h("div", { class: "empty" }, "No MetaMorpho vault is deployed on this network yet. Markets are on the Borrow tab."));
    return;
  }
  const body = h("div", null, loading("Reading the vaults…"));
  el.append(body);
  const me = account(env);
  const vs = await Promise.all(vaults.map(async (c) => {
    try {
      const v = await store.vault(c.evm, fresh);
      let mine = null;
      if (me) mine = await v.contract.balanceOf(me).then((s) => v.contract.convertToAssets(s)).catch(() => null);
      return { c, v, mine };
    } catch (e) {
      return { c, err: e };
    }
  }));
  const ok = vs.filter((x) => x.v);
  const byAsset = new Map();
  for (const { v } of ok) byAsset.set(v.asset.symbol, { tok: v.asset, sum: (byAsset.get(v.asset.symbol)?.sum || 0n) + v.totalAssets });
  const rows = vs.map(({ c, v, mine, err }) => {
    if (err) return h("tr", null, h("td", { class: "cname" }, c.name || short(c.evm)), h("td", { colspan: "6" }, h("span", { class: "note err" }, `Could not read the vault: ${errText(err)}`)));
    return linkRow(`#vault/${v.address.toLowerCase()}`, [
      h("td", { class: "cname" }, h("a", { href: `#vault/${v.address.toLowerCase()}` }, v.name), h("div", { class: "faint sm" }, v.symbol)),
      h("td", null, amt(v.totalAssets, v.asset)),
      h("td", null, amt(v.liquidity, v.asset)),
      h("td", null, v.curator === "0x0000000000000000000000000000000000000000" ? h("span", { class: "faint" }, "none") : addrView(env, v.curator, "curator address")),
      h("td", null, v.collaterals.length ? v.collaterals.join(", ") : h("span", { class: "faint" }, "no market enabled yet")),
      h("td", null, v.apy === null ? h("span", { class: "faint", title: "The vault holds nothing yet" }, "-") : h("b", null, pct(v.apy))),
      h("td", null, !me ? h("span", { class: "faint" }, "-") : mine === null ? h("span", { class: "faint" }, "unavailable") : amt(mine, v.asset)),
    ]);
  });
  body.replaceChildren(
    stats([...[...byAsset.values()].map(({ tok, sum }) => ["Total deposits", amt(sum, tok)]), ["Vaults", String(ok.length)]]),
    table(["Vault", "Total deposits", "Liquidity", "Curator", "Collateral", "APY", "Your deposit"], rows, [1, 2, 5, 6]),
  );
}

// ---------------------------------------------------------------- Borrow

async function borrowView(ctx, el, fresh) {
  const { env, store } = ctx;
  el.append(h("div", { class: "mtitle" }, h("h2", null, "Borrow"),
    h("p", { class: "muted sm" }, "Morpho Blue markets: one collateral token, one loan token, an oracle, an interest rate model and a liquidation LTV (LLTV) each. Open a market to supply collateral and borrow, repay, or lend the loan token directly.")));
  const body = h("div", null, loading("Reading CreateMarket logs…"));
  el.append(body);
  let ms;
  try {
    ms = (await store.allMarkets(fresh)).filter((m) => !m.idle);
  } catch (e) {
    body.replaceChildren(h("p", { class: "note err" }, `Could not read CreateMarket logs: ${errText(e)}`));
    return;
  }
  const me = account(env);
  const mine = new Map();
  if (me) await Promise.all(ms.map((mk) => store.position(mk, me).then((p) => mine.set(mk.id, p)).catch(() => null)));
  const idIn = input({ label: "Open a market by id", hint: "bytes32", placeholder: "0x...", mono: true });
  const go = h("button", { type: "button", class: "btn sm" }, "Open");
  go.addEventListener("click", () => {
    const id = idIn.value.trim().toLowerCase();
    if (!/^0x[0-9a-f]{64}$/.test(id)) {
      idIn.note.replaceChildren(h("span", { class: "err" }, "a market id is 32 bytes: 0x and 64 hex digits"));
      idIn.el.setAttribute("aria-invalid", "true");
      return;
    }
    location.hash = `#market/${id}`;
  });
  const finder = h("div", { class: "fform arow" }, idIn.wrap, h("div", { class: "factions" }, go));
  if (!ms.length) {
    body.replaceChildren(h("div", { class: "empty" }, "No markets yet. Markets appear here once createMarket has been called on this Morpho deployment."), finder);
    return;
  }
  const rows = ms.map((mk) => {
    const p = mine.get(mk.id);
    const tags = p ? [p.borrowed > 0n ? "borrowing" : null, p.collateral > 0n && p.borrowed === 0n ? "collateral" : null, p.supplied > 0n ? "supplying" : null].filter(Boolean) : [];
    return linkRow(`#market/${mk.id}`, [
      h("td", { class: "cname" }, h("a", { href: `#market/${mk.id}` }, marketName(mk)), h("div", { class: "faint sm mono" }, short(mk.id)), tags.length ? h("div", null, tags.map((t) => h("span", { class: "kind mtag" }, t))) : null),
      h("td", null, lltvPct(mk.mp.lltv)),
      h("td", null, amt(mk.m.totalSupplyAssets, mk.loan)),
      h("td", null, amt(mk.liquidity, mk.loan)),
      h("td", null, pct(mk.util)),
      h("td", null, mk.supplyApy === null ? h("span", { class: "faint" }, "IRM unavailable") : pct(mk.supplyApy)),
      h("td", null, mk.borrowApy === null ? h("span", { class: "faint" }, "IRM unavailable") : h("b", null, pct(mk.borrowApy))),
    ]);
  });
  body.replaceChildren(
    table(["Market (collateral / loan)", "LLTV", "Total supplied", "Liquidity", "Utilization", "Supply APY", "Borrow APY"], rows, [1, 2, 3, 4, 5, 6]),
    finder,
  );
}

// ---------------------------------------------------------------- Dashboard

async function dashboardView(ctx, el, fresh) {
  const { env, store, vaults } = ctx;
  el.append(h("div", { class: "mtitle" }, h("h2", null, "Dashboard"), h("p", { class: "muted sm" }, "Your vault deposits and market positions, with interest accrued to the latest block.")));
  const me = account(env);
  if (!me) {
    el.append(h("div", { class: "empty" }, "Connect a wallet to see your positions."));
    return;
  }
  const body = h("div", null, loading("Reading your positions…"));
  el.append(body);
  const [vs, ms] = await Promise.all([
    Promise.all(vaults.map(async (c) => {
      try {
        const v = await store.vault(c.evm, fresh);
        const shares = await v.contract.balanceOf(me);
        return shares > 0n ? { v, shares, assets: await v.contract.convertToAssets(shares) } : null;
      } catch (e) {
        return null;
      }
    })),
    store.allMarkets(fresh).catch(() => []),
  ]);
  const deposits = vs.filter(Boolean);
  const pos = (await Promise.all(ms.filter((m) => !m.idle).map((mk) => store.position(mk, me).then((p) => ({ mk, p })).catch(() => null)))).filter(Boolean);
  const lends = pos.filter(({ p }) => p.supplied > 0n);
  const borrows = pos.filter(({ p }) => p.borrowed > 0n || p.collateral > 0n);
  if (!deposits.length && !lends.length && !borrows.length) {
    body.replaceChildren(h("div", { class: "empty" }, "No positions yet. ", h("a", { href: "#earn" }, "Deposit in a vault"), " or ", h("a", { href: "#borrow" }, "open a market"), "."));
    return;
  }
  const sum = (list, f) => {
    const m = new Map();
    for (const x of list) { const [tok, v] = f(x); m.set(tok.symbol, { tok, v: (m.get(tok.symbol)?.v || 0n) + v }); }
    return [...m.values()];
  };
  const kids = [stats([
    ...sum([...deposits.map((d) => [d.v.asset, d.assets]), ...lends.map(({ mk, p }) => [mk.loan, p.supplied])], (x) => x).map(({ tok, v }) => ["Supplied", amt(v, tok)]),
    ...sum(borrows.filter(({ p }) => p.borrowed > 0n).map(({ mk, p }) => [mk.loan, p.borrowed]), (x) => x).map(({ tok, v }) => ["Borrowed", amt(v, tok)]),
    ["Positions", String(deposits.length + lends.length + borrows.length)],
  ])];
  if (deposits.length) {
    kids.push(panel("Vault deposits", table(["Vault", "Deposit", "Shares", "APY"], deposits.map(({ v, shares, assets }) => linkRow(`#vault/${v.address.toLowerCase()}`, [
      h("td", { class: "cname" }, h("a", { href: `#vault/${v.address.toLowerCase()}` }, v.name)),
      h("td", null, h("b", null, amt(assets, v.asset))),
      h("td", null, `${amt(shares, { decimals: v.decimals, symbol: v.symbol })}`),
      h("td", null, pct(v.apy)),
    ])), [1, 2, 3])));
  }
  if (borrows.length) {
    kids.push(panel("Borrow positions", table(["Market", "Collateral", "Borrowed", "LTV / LLTV", "Health factor", "Liquidation price", "Borrow APY"], borrows.map(({ mk, p }) => {
      const hl = mk.price === null ? null : health(p.collateral, mk.price, mk.mp.lltv, p.borrowed);
      const lp = liquidationPrice(p.collateral, mk.mp.lltv, p.borrowed);
      return linkRow(`#market/${mk.id}`, [
        h("td", { class: "cname" }, h("a", { href: `#market/${mk.id}` }, marketName(mk))),
        h("td", null, amt(p.collateral, mk.coll, 4)),
        h("td", null, amt(p.borrowed, mk.loan)),
        h("td", null, `${hl && hl.ltv !== null ? pct(hl.ltv) : "-"} / ${lltvPct(mk.mp.lltv)}`),
        h("td", null, hl ? hfText(hl.factor) : h("span", { class: "faint" }, "oracle unavailable")),
        h("td", null, lp === null ? h("span", { class: "faint" }, "-") : `${priceText(mk, lp, 4)} ${mk.loan.symbol}`),
        h("td", null, pct(mk.borrowApy)),
      ]);
    }), [1, 2, 3, 4, 5, 6])));
  }
  if (lends.length) {
    kids.push(panel("Market supply", table(["Market", "Supplied", "Supply APY"], lends.map(({ mk, p }) => linkRow(`#market/${mk.id}`, [
      h("td", { class: "cname" }, h("a", { href: `#market/${mk.id}` }, marketName(mk))),
      h("td", null, h("b", null, amt(p.supplied, mk.loan))),
      h("td", null, pct(mk.supplyApy)),
    ])), [1, 2])));
  }
  body.replaceChildren(...kids);
}

