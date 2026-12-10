// Uniswap v4 app: the page shell. Three views as in the original interface,
// Swap, Explore (pools, transactions, a pool's page) and Positions (the
// account's positions, a position's page, a new position), routed by the URL
// hash so links and the back button work. Contract addresses come from the
// page config (registry deployments); a periphery contract that is not
// deployed turns its part off and says so.
//
// Permit2 signatures (permit, PERMIT2_PERMIT) need a secp256k1 key, which a
// Starknet account does not have (eip1193.js), so allowances are Permit2.approve
// calls. Every action is one wallet transaction (wallet_sendCalls): the
// approvals still missing, then the action. WETH is address 0 on this
// deployment, so WRAP/UNWRAP are not offered.

import { h, panel, addrView, account } from "./common.js";
import { faucetPanel } from "./faucet.js";
import { Store } from "./uniswap-data.js";
import { CSS } from "./uniswap-css.js";
import { addIconCss } from "./uniswap-icons.js";
import { swapView } from "./uniswap-swap.js";
import { exploreView, poolView } from "./uniswap-explore.js";
import { positionsView, positionView, newPositionView } from "./uniswap-positions.js";

const PARTS = [
  ["poolManager", "PoolManager", "pools, swaps and liquidity all run here"],
  ["permit2", "Permit2", "token allowances for the router and the PositionManager"],
  ["router", "UniversalRouter v2", "swaps"],
  ["positionManager", "PositionManager", "positions: mint, add, remove, collect"],
  ["stateView", "StateView", "price, liquidity and fees owed of each pool"],
  ["quoter", "V4Quoter", "swap quotes"],
];

export async function mount(box, env) {
  const u = env.cfg.uniswap;
  if (!document.getElementById("uni-css")) document.head.append(h("style", { id: "uni-css" }, CSS));
  addIconCss();
  const contracts = h("details", { class: "tcollapse uni-contracts" }, h("summary", null, "Contracts on this network"), h("div", { class: "table", style: "margin:16px" }, h("table", null,
    h("thead", null, h("tr", null, ["Contract", "Used for", "EVM address", "Status"].map((t) => h("th", { scope: "col" }, t)))),
    h("tbody", null, PARTS.map(([k, name, use]) => {
      const c = u[k];
      return h("tr", null, h("td", null, c && c.slug ? h("a", { href: `/contracts/${c.slug}/` }, name) : name), h("td", { class: "faint" }, use),
        h("td", null, c && c.evm ? addrView(env, c.evm, `${name} address`) : h("span", { class: "faint" }, "-")),
        h("td", null, c && c.evm ? h("span", { class: "pill ok" }, "deployed") : h("span", { class: "pill" }, "not deployed yet")));
    })))));
  if (!u.poolManager || !u.poolManager.evm) {
    box.replaceChildren(h("div", { class: "uni-empty" }, h("b", null, "The PoolManager is not deployed on this network yet.")), contracts);
    return;
  }

  const activity = h("div", { class: "txlist" });
  const refreshers = new Set();
  const ctx = {
    env, u, activity,
    store: new Store(env),
    settings: { slippageBps: 50, auto: true, deadlineMin: 30 },
    swap: { tin: null, tout: null, exact: "in", typed: "" },
    onRefresh: (fn) => refreshers.add(fn),
    // After a confirmed transaction: read pools, logs and balances again, then let the view update.
    refresh: async () => {
      await ctx.store.loadPools(true).catch(() => {});
      ctx.store.loadEvents(true).catch(() => {});
      for (const fn of [...refreshers]) fn();
    },
    connect: () => {
      const b = document.querySelector("#app-wallet button.btn.primary");
      if (b) { b.scrollIntoView({ block: "center" }); b.click(); }
    },
  };
  // The faucet ("Get test tUSD") sits beside the views that spend tUSD.
  const faucet = faucetPanel(env, activity, () => ctx.refresh());
  ctx.faucetEl = faucet;
  if (faucet) faucet.id = "faucet";
  ctx.sideFor = () => h("div", { class: "uni-side" }, faucet);

  const tabs = h("nav", { class: "xtabs", "aria-label": "Uniswap" });
  const view = h("div", { class: "uni-view" });
  box.replaceChildren(
    h("div", { class: "uni-nav" }, tabs),
    view,
    // Shown once there is a transaction (CSS :has).
    h("section", { class: "apanel uni-activity" }, h("h2", null, "Transactions from this page"), activity),
    contracts);

  const route = () => {
    refreshers.clear();
    const raw = location.hash.replace(/^#\/?/, "");
    const [path, query] = raw.split("?");
    const parts = path.split("/").filter(Boolean);
    const params = new URLSearchParams(query || "");
    const top = parts[0] === "explore" || parts[0] === "pool" ? "explore" : parts[0] === "positions" || parts[0] === "position" ? "positions" : "swap";
    tabs.replaceChildren(...[["swap", "#/swap", "Swap"], ["explore", "#/explore", "Explore"], ["positions", "#/positions", "Positions"]].map(([k, href, t]) =>
      h("a", { href, "aria-selected": String(top === k), role: "tab" }, t)));
    if (parts[0] === "explore") exploreView(ctx, view, parts[1]);
    else if (parts[0] === "pool" && parts[1]) poolView(ctx, view, parts[1]);
    else if (parts[0] === "positions" && parts[1] === "new") newPositionView(ctx, view, params);
    else if (parts[0] === "positions") positionsView(ctx, view);
    else if (parts[0] === "position" && parts[1] && /^\d+$/.test(parts[1])) positionView(ctx, view, parts[1]);
    else swapView(ctx, view, params);
  };
  window.addEventListener("hashchange", () => { route(); if (view.getBoundingClientRect().top < 0) view.scrollIntoView(); });
  let who = account(env);
  env.onAccount(() => { if (account(env) !== who) { who = account(env); route(); } });
  route();
}

export { panel };
