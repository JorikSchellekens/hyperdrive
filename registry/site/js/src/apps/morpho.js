// Morpho app, laid out like Morpho's own: Earn (MetaMorpho vaults), Borrow
// (Morpho Blue markets), a market page (supply, withdraw, collateral,
// borrow, repay with previews of the position after the action), a vault
// page (deposit, withdraw) and a positions dashboard; Morpho Vault V2 vaults
// in Earn with their own page (morpho-vault2.js) and Curate, which creates and
// sets one up (morpho-curate.js). Routes are the URL hash: #earn, #borrow,
// #dashboard, #curate, #curate/<vault>, #market/<id>, #vault/<address>. Each
// action is one wallet transaction (approvals batched in front through
// wallet_sendCalls). Rates come from the markets' IRMs and state
// (morpho-math.js); balances, prices and positions from chain reads,
// batched through Multicall3 (morpho-batch.js).

import { h, account, panel, errText, short, addrView, connectButton } from "./common.js";
import { faucetPanel } from "./faucet.js";
import { Store, MORPHO_ABI, pct, amt, lltvPct, marketName, priceText } from "./morpho-data.js";
import { stats, linkRow, table, hfText, skel, empty, tokenMark, pairMarks } from "./morpho-ui.js";
import { addIconCss } from "./uniswap-icons.js";
import { health, liquidationPrice } from "./morpho-math.js";
import { marketView } from "./morpho-market.js";
import { vaultView } from "./morpho-vault.js";
import { V2Store, v2Name } from "./morpho-v2.js";
import { vault2View, v2Rows } from "./morpho-vault2.js";
import { curateView } from "./morpho-curate.js";

export { MORPHO_ABI, marketId } from "./morpho-data.js";

export async function mount(box, env) {
  addIconCss();
  const store = new Store(env);
  const vaults = (env.cfg.vaults || []).filter((v) => v.evm);
  const out = h("div", { class: "txlist" });
  // Vault V2: the factory may not be deployed on this network (Earn then
  // lists MetaMorpho vaults only, and #curate says so).
  const v2 = new V2Store(store, env.cfg.v2);
  const ctx = { env, store, vaults, v2, out, faucet: null, render: null };
  ctx.faucet = faucetPanel(env, out, () => ctx.render(true));
  const tabs = [["earn", "Earn"], ["borrow", "Borrow"], ["dashboard", "Dashboard"], ...(v2.factory ? [["curate", "Curate"]] : [])];
  const nav = h("nav", { class: "xtabs mnav", "aria-label": "Morpho", role: "tablist" }, tabs.map(([k, t]) => h("a", { href: `#${k}`, role: "tab", "data-tab": k }, t)));
  const view = h("div", { class: "mview" });
  const start = env.cfg.start || (vaults.length || v2.factory ? "earn" : "borrow");
  let shown = null;

  ctx.render = (fresh) => {
    const route = (location.hash.slice(1) || start).toLowerCase();
    const [name, arg] = route.split("/");
    const tab = name === "market" ? "borrow" : name === "vault" ? "earn" : name;
    const isV1 = (a) => vaults.some((c) => c.evm.toLowerCase() === a);
    for (const a of nav.children) a.setAttribute("aria-selected", String(a.dataset.tab === tab));
    const page = h("div", { class: "mpage" });
    const el = h("div");
    page.append(el);
    // List views get the faucet and the activity list under them; the market
    // and vault pages put them under their action card. The activity panel
    // shows once there is a transaction (CSS :has on an empty .txlist).
    if (name !== "market" && name !== "vault" && name !== "curate") page.append(h("div", { class: "grid2 mfoot" }, h("div", null, ctx.faucet), panel("Activity", ctx.out)));
    view.replaceChildren(page);
    if (shown !== route) window.scrollTo?.(0, 0);
    shown = route;
    const run = name === "earn" ? earnView(ctx, el, fresh)
      : name === "dashboard" ? dashboardView(ctx, el, fresh)
        : name === "curate" ? curateView(ctx, el, arg, fresh)
          : name === "market" && /^0x[0-9a-f]{64}$/.test(arg || "") ? marketView(ctx, el, arg, fresh)
            : name === "vault" && /^0x[0-9a-f]{40}$/.test(arg || "") ? (isV1(arg) || !v2.factory ? vaultView(ctx, el, arg, fresh) : vault2View(ctx, el, arg, fresh))
              : borrowView(ctx, el, fresh);
    run.catch((e) => el.replaceChildren(h("div", { class: "note err mload" }, `Could not read the chain: ${errText(e, MORPHO_ABI)}`,
      " ", h("button", { type: "button", class: "btn sm", onclick: () => ctx.render(true) }, "Retry"))));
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

/// A view's title row: heading, one line of explanation, optional actions.
export function title(name, text, ...actions) {
  return h("div", { class: "mtitle" }, h("div", { class: "mhrow" }, h("h2", null, name), actions.length ? h("span", { class: "grow" }) : null, ...actions),
    text ? h("p", { class: "muted sm" }, text) : null);
}

/// Collateral tokens as marks with their symbols.
const marks = (toks) => h("span", { class: "mmarks" }, toks.map((t) => h("span", { class: "mtok" }, tokenMark(t, 18), h("span", null, t.symbol))));

// ---------------------------------------------------------------- Earn

async function earnView(ctx, el, fresh) {
  const { env, store, vaults, v2 } = ctx;
  el.append(title("Earn", "Deposit into a Morpho vault. A MetaMorpho vault lends deposits to the Morpho Blue markets its curator enables, up to each market's cap; a Vault V2 (marked V2) does the same through adapters, within caps its curator sets, and its allocators move the assets. APY: the supply APY of those markets weighted by the vault's assets in each, less the vault's fees."));
  // Vault V2 is optional: say so when the network has no VaultV2Factory.
  const noV2 = env.cfg.v2 && !v2.factory ? h("p", { class: "faint sm mgap" }, "Vault V2: VaultV2Factory is not deployed on this network, so only MetaMorpho vaults are listed.") : null;
  if (!vaults.length && !v2.factory) {
    el.append(empty("No Morpho vault is deployed on this network yet. Markets are on the Borrow tab.", h("a", { class: "btn sm", href: "#borrow" }, "Open Borrow")), noV2 || "");
    return;
  }
  const body = h("div", null, skel(Math.max(1, Math.min(vaults.length, 3)), "Reading the vaults"));
  el.append(body);
  const me = account(env);
  const v2P = v2Rows(ctx, me, fresh);
  const vs = await Promise.all(vaults.map(async (c) => {
    try {
      const [v, shares] = await Promise.all([store.vault(c.evm, fresh), me ? store.vault(c.evm).then((x) => x.contract.balanceOf(me)).catch(() => null) : null]);
      const mine = shares === null ? null : shares === 0n ? 0n : await v.contract.convertToAssets(shares).catch(() => null);
      return { c, v, mine };
    } catch (e) {
      return { c, err: e };
    }
  }));
  const v2s = await v2P;
  const ok = [...vs.filter((x) => x.v), ...v2s.filter((x) => x.v)];
  if (!vs.length && !v2s.length) {
    body.replaceChildren(empty("No vault yet. Create a Vault V2 in Curate, or open a market on the Borrow tab.", h("a", { class: "btn primary sm", href: "#curate" }, "Create a vault"), h("a", { class: "btn sm", href: "#borrow" }, "Open Borrow")));
    return;
  }
  const byAsset = new Map();
  for (const { v } of ok) byAsset.set(v.asset.symbol, { tok: v.asset, sum: (byAsset.get(v.asset.symbol)?.sum || 0n) + v.totalAssets, liq: (byAsset.get(v.asset.symbol)?.liq || 0n) + v.liquidity });
  const rows = vs.map(({ c, v, mine, err }) => {
    if (err) return h("tr", null, h("td", { class: "cname" }, c.name || short(c.evm)), h("td", { colspan: "6" }, h("span", { class: "note err" }, `Could not read the vault: ${errText(err)}`)));
    const colls = [...new Map(v.queue.filter((q) => !q.mk.idle && q.cap > 0n).map((q) => [q.mk.coll.symbol, q.mk.coll])).values()];
    return linkRow(`#vault/${v.address.toLowerCase()}`, [
      h("td", { class: "cname" }, h("a", { class: "mname", href: `#vault/${v.address.toLowerCase()}` }, tokenMark(v.asset, 28), h("span", null, h("b", null, v.name), h("span", { class: "faint sm" }, v.symbol)))),
      h("td", null, amt(v.totalAssets, v.asset)),
      h("td", null, amt(v.liquidity, v.asset)),
      h("td", null, v.curator === "0x0000000000000000000000000000000000000000" ? h("span", { class: "faint" }, "none") : addrView(env, v.curator, "curator address")),
      h("td", null, colls.length ? marks(colls) : h("span", { class: "faint" }, "no market yet")),
      h("td", null, v.apy === null ? h("span", { class: "faint", title: "The vault holds nothing yet" }, "-") : h("b", null, pct(v.apy))),
      h("td", null, !me ? h("span", { class: "faint" }, "-") : mine === null ? h("span", { class: "faint" }, "unavailable") : mine === 0n ? h("span", { class: "faint" }, "0") : h("b", null, amt(mine, v.asset))),
    ]);
  });
  body.replaceChildren(
    stats([...[...byAsset.values()].flatMap(({ tok, sum, liq }) => [["Total deposits", amt(sum, tok)], ["Liquidity", amt(liq, tok)]]), ["Vaults", String(ok.length)]]),
    table(["Vault", "Total deposits", "Liquidity", "Curator", "Collateral", "APY", "Your deposit"], [...rows, ...v2s.map((x) => x.row)], [1, 2, 5, 6], { 3: "lo-md", 4: "lo-md" }),
    noV2 || "",
  );
}

// ---------------------------------------------------------------- Borrow

async function borrowView(ctx, el, fresh) {
  const { env, store } = ctx;
  el.append(title("Borrow", "Morpho Blue markets: one collateral token, one loan token, an oracle, an interest rate model and a liquidation LTV (LLTV) each. Open a market to supply collateral and borrow, repay, or lend the loan token."));
  const body = h("div", null, skel(2, "Reading the markets"));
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
  // Opening a market by id is a tool for integrators: in a disclosure.
  const idIn = h("input", { class: "mono", type: "text", placeholder: "0x… (32 bytes)", spellcheck: "false", autocomplete: "off", "aria-label": "Market id" });
  const note = h("p", { class: "note sm" });
  const go = h("button", { type: "button", class: "btn sm" }, "Open");
  const open = () => {
    const id = idIn.value.trim().toLowerCase();
    if (!/^0x[0-9a-f]{64}$/.test(id)) {
      note.replaceChildren(h("span", { class: "err" }, "A market id is 32 bytes: 0x and 64 hex digits."));
      idIn.setAttribute("aria-invalid", "true");
      return;
    }
    location.hash = `#market/${id}`;
  };
  go.addEventListener("click", open);
  idIn.addEventListener("keydown", (e) => { if (e.key === "Enter") open(); });
  const finder = h("details", { class: "mfinder" }, h("summary", null, "Open a market by id"),
    h("div", { class: "mfindrow" }, idIn, go), note);
  if (!ms.length) {
    body.replaceChildren(empty("No markets yet. Markets appear here once createMarket has been called on this Morpho deployment."), finder);
    return;
  }
  const rows = ms.map((mk) => {
    const p = mine.get(mk.id);
    const tags = p ? [p.borrowed > 0n ? "borrowing" : null, p.collateral > 0n && p.borrowed === 0n ? "collateral" : null, p.supplied > 0n ? "supplying" : null].filter(Boolean) : [];
    return linkRow(`#market/${mk.id}`, [
      h("td", { class: "cname" }, h("a", { class: "mname", href: `#market/${mk.id}` }, pairMarks(mk.coll, mk.loan, 26), h("span", null, h("b", null, marketName(mk)),
        tags.length ? h("span", null, tags.map((t) => h("span", { class: "kind mtag" }, t))) : null))),
      h("td", null, h("span", { class: "mchip" }, lltvPct(mk.mp.lltv))),
      h("td", null, amt(mk.m.totalSupplyAssets, mk.loan)),
      h("td", null, amt(mk.liquidity, mk.loan)),
      h("td", null, h("span", { class: "mutil" }, h("span", { class: "mutilbar", "aria-hidden": "true" }, h("i", { style: `width:${Math.min(100, (mk.util || 0) * 100).toFixed(1)}%` })), pct(mk.util))),
      h("td", null, mk.supplyApy === null ? h("span", { class: "faint" }, "IRM unavailable") : pct(mk.supplyApy)),
      h("td", null, mk.borrowApy === null ? h("span", { class: "faint" }, "IRM unavailable") : h("b", null, pct(mk.borrowApy))),
    ]);
  });
  body.replaceChildren(
    table(["Market", "LLTV", "Total supplied", "Liquidity", "Utilization", "Supply APY", "Borrow APY"], rows, [2, 3, 4, 5, 6], { 4: "lo-md" }),
    finder,
  );
}

// ---------------------------------------------------------------- Dashboard

async function dashboardView(ctx, el, fresh) {
  const { env, store, vaults, v2 } = ctx;
  el.append(title("Dashboard", "Your vault deposits and market positions, with interest accrued to the latest block."));
  const me = account(env);
  if (!me) {
    el.append(empty("Connect a wallet to see your positions.", connectButton()));
    return;
  }
  const body = h("div", null, skel(2, "Reading your positions"));
  el.append(body);
  const [vs, ms, v2s] = await Promise.all([
    Promise.all(vaults.map(async (c) => {
      try {
        const [v, shares] = await Promise.all([store.vault(c.evm, fresh), store.vault(c.evm).then((x) => x.contract.balanceOf(me))]);
        return shares > 0n ? { v, shares, assets: await v.contract.convertToAssets(shares) } : null;
      } catch (e) {
        return null;
      }
    })),
    store.allMarkets(fresh).catch(() => []),
    v2.list(fresh).catch(() => []).then((list) => Promise.all(list.map(async (c) => {
      try {
        const v = await v2.vault(c.address, fresh);
        const shares = await v.contract.balanceOf(me);
        return shares > 0n ? { v: { ...v, name: v2Name(v), symbol: v.symbol || "shares" }, shares, assets: await v.contract.convertToAssets(shares) } : null;
      } catch (e) {
        return null;
      }
    }))),
  ]);
  const deposits = [...vs, ...v2s].filter(Boolean);
  const pos = (await Promise.all(ms.filter((m) => !m.idle).map((mk) => store.position(mk, me).then((p) => ({ mk, p })).catch(() => null)))).filter(Boolean);
  const lends = pos.filter(({ p }) => p.supplied > 0n);
  const borrows = pos.filter(({ p }) => p.borrowed > 0n || p.collateral > 0n);
  if (!deposits.length && !lends.length && !borrows.length) {
    body.replaceChildren(empty("No positions yet.", h("a", { class: "btn primary sm", href: "#earn" }, "Deposit in a vault"), h("a", { class: "btn sm", href: "#borrow" }, "Open a market")));
    return;
  }
  const sum = (list) => {
    const m = new Map();
    for (const [tok, v] of list) m.set(tok.symbol, { tok, v: (m.get(tok.symbol)?.v || 0n) + v });
    return [...m.values()];
  };
  const kids = [stats([
    ...sum([...deposits.map((d) => [d.v.asset, d.assets]), ...lends.map(({ mk, p }) => [mk.loan, p.supplied])]).map(({ tok, v }) => ["Supplied", amt(v, tok)]),
    ...sum(borrows.filter(({ p }) => p.borrowed > 0n).map(({ mk, p }) => [mk.loan, p.borrowed])).map(({ tok, v }) => ["Borrowed", amt(v, tok)]),
    ["Positions", String(deposits.length + lends.length + borrows.length)],
  ])];
  if (deposits.length) {
    kids.push(panel("Vault deposits", table(["Vault", "Deposit", "Shares", "APY"], deposits.map(({ v, shares, assets }) => linkRow(`#vault/${v.address.toLowerCase()}`, [
      h("td", { class: "cname" }, h("a", { class: "mname", href: `#vault/${v.address.toLowerCase()}` }, tokenMark(v.asset, 24), h("b", null, v.name))),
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
        h("td", { class: "cname" }, h("a", { class: "mname", href: `#market/${mk.id}` }, pairMarks(mk.coll, mk.loan, 22), h("b", null, marketName(mk)))),
        h("td", null, amt(p.collateral, mk.coll, 4)),
        h("td", null, amt(p.borrowed, mk.loan)),
        h("td", null, `${hl && hl.ltv !== null ? pct(hl.ltv) : "-"} / ${lltvPct(mk.mp.lltv)}`),
        h("td", null, hl ? hfText(hl.factor) : h("span", { class: "faint" }, "oracle unavailable")),
        h("td", null, lp === null ? h("span", { class: "faint" }, "-") : `${priceText(mk, lp, 4)} ${mk.loan.symbol}`),
        h("td", null, pct(mk.borrowApy)),
      ]);
    }), [1, 2, 3, 4, 5, 6], { 6: "lo-md" })));
  }
  if (lends.length) {
    kids.push(panel("Market supply", table(["Market", "Supplied", "Supply APY"], lends.map(({ mk, p }) => linkRow(`#market/${mk.id}`, [
      h("td", { class: "cname" }, h("a", { class: "mname", href: `#market/${mk.id}` }, pairMarks(mk.coll, mk.loan, 22), h("b", null, marketName(mk)))),
      h("td", null, h("b", null, amt(p.supplied, mk.loan))),
      h("td", null, pct(mk.supplyApy)),
    ])), [1, 2])));
  }
  body.replaceChildren(...kids);
}
