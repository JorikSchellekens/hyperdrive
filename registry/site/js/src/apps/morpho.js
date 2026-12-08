// Morpho Blue app: markets from CreateMarket logs, a position's supply,
// borrow and collateral, health from the market's oracle, and the six
// position calls (supply, withdraw, borrow, repay, supplyCollateral,
// withdrawCollateral), in ethers v6 over the EIP-1193 provider. Supply,
// repay and supplyCollateral are one wallet transaction each: the token
// approval when the allowance is short, then the Morpho call.

import { Contract, AbiCoder, keccak256, Interface } from "ethers";
import {
  h, ethersOf, signerOf, account, fmt, tiles, panel, input, amountInput, runTx, runBatch, callOf, approveCalls, action, errText, tokenInfo, addrView, short, group,
} from "./common.js";
import { faucetPanel } from "./faucet.js";
import { toAssetsDown, toAssetsUp, health, borrowApy } from "./morpho-math.js";

const MP = "(address loanToken, address collateralToken, address oracle, address irm, uint256 lltv)";
export const MORPHO_ABI = [
  `function market(bytes32 id) view returns (uint128 totalSupplyAssets, uint128 totalSupplyShares, uint128 totalBorrowAssets, uint128 totalBorrowShares, uint128 lastUpdate, uint128 fee)`,
  `function idToMarketParams(bytes32 id) view returns ${MP}`,
  `function position(bytes32 id, address user) view returns (uint256 supplyShares, uint128 borrowShares, uint128 collateral)`,
  `function supply(${MP} marketParams, uint256 assets, uint256 shares, address onBehalf, bytes data) returns (uint256, uint256)`,
  `function withdraw(${MP} marketParams, uint256 assets, uint256 shares, address onBehalf, address receiver) returns (uint256, uint256)`,
  `function borrow(${MP} marketParams, uint256 assets, uint256 shares, address onBehalf, address receiver) returns (uint256, uint256)`,
  `function repay(${MP} marketParams, uint256 assets, uint256 shares, address onBehalf, bytes data) returns (uint256, uint256)`,
  `function supplyCollateral(${MP} marketParams, uint256 assets, address onBehalf, bytes data)`,
  `function withdrawCollateral(${MP} marketParams, uint256 assets, address onBehalf, address receiver)`,
  // EventsLib: not in solc's ABI of the contract (emitted from a library).
  `event CreateMarket(bytes32 indexed id, ${MP} marketParams)`,
  // ErrorsLib reverts with strings ("insufficient collateral", ...): ethers decodes those itself.
];
const ORACLE_ABI = ["function price() view returns (uint256)"];
const IRM_ABI = [`function borrowRateView(${MP} marketParams, (uint128,uint128,uint128,uint128,uint128,uint128) market) view returns (uint256)`];

export function marketId(params) {
  return keccak256(AbiCoder.defaultAbiCoder().encode(["address", "address", "address", "address", "uint256"], [params.loanToken, params.collateralToken, params.oracle, params.irm, params.lltv]));
}

export async function mount(box, env) {
  const c = env.cfg.contract;
  const p = ethersOf(env);
  const morpho = new Contract(c.evm, MORPHO_ABI, p);
  const iface = new Interface(MORPHO_ABI);
  const list = h("div", null, h("p", { class: "faint" }, "Reading CreateMarket logs…"));
  const detail = h("div");
  const out = h("div", { class: "txlist" });
  const markets = new Map();
  let current = null;

  const loadMarket = async (id) => {
    const params = await morpho.idToMarketParams(id);
    if (params.loanToken === "0x0000000000000000000000000000000000000000") throw new Error(`no market ${short(id)}`);
    const mp = { loanToken: params.loanToken, collateralToken: params.collateralToken, oracle: params.oracle, irm: params.irm, lltv: params.lltv };
    const [m, loan, coll] = await Promise.all([morpho.market(id), tokenInfo(env, mp.loanToken), tokenInfo(env, mp.collateralToken)]);
    let price = null, rate = null;
    try {
      price = await new Contract(mp.oracle, ORACLE_ABI, p).price();
    } catch (e) { /* oracle without code or reverting */ }
    if (mp.irm !== "0x0000000000000000000000000000000000000000") {
      try {
        rate = await new Contract(mp.irm, IRM_ABI, p).borrowRateView([mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv], [m[0], m[1], m[2], m[3], m[4], m[5]]);
      } catch (e) { /* IRM unreachable */ }
    }
    const mk = { id, mp, m: { totalSupplyAssets: m[0], totalSupplyShares: m[1], totalBorrowAssets: m[2], totalBorrowShares: m[3], lastUpdate: m[4], fee: m[5] }, loan, coll, price, rate };
    markets.set(id, mk);
    return mk;
  };

  const renderList = () => {
    if (!markets.size) {
      list.replaceChildren(h("div", { class: "empty" }, "No markets yet. CreateMarket has not been called on this deployment; markets appear here once they are created."));
      return;
    }
    const rows = [...markets.values()].map((mk) => {
      const util = mk.m.totalSupplyAssets ? Number((mk.m.totalBorrowAssets * 10000n) / mk.m.totalSupplyAssets) / 100 : 0;
      const tr = h("tr", { class: current === mk.id ? "sel" : null },
        h("td", null, h("button", { type: "button", class: "lnk", onclick: () => open(mk.id) }, `${mk.coll.symbol} / ${mk.loan.symbol}`), h("div", { class: "mono faint sm" }, short(mk.id))),
        h("td", { class: "num" }, `${fmt(mk.mp.lltv * 100n, 18, 2)}%`),
        h("td", { class: "num" }, mk.price === null ? h("span", { class: "faint" }, "unavailable") : fmt(mk.price, 36 + mk.loan.decimals - mk.coll.decimals, 6)),
        h("td", { class: "num" }, `${fmt(mk.m.totalSupplyAssets, mk.loan.decimals, 2)} ${mk.loan.symbol}`),
        h("td", { class: "num" }, `${fmt(mk.m.totalBorrowAssets, mk.loan.decimals, 2)} ${mk.loan.symbol}`),
        h("td", { class: "num" }, `${util.toFixed(2)}%`),
        h("td", { class: "num" }, mk.rate === null ? h("span", { class: "faint" }, "unavailable") : `${(borrowApy(mk.rate) * 100).toFixed(2)}%`),
      );
      return tr;
    });
    list.replaceChildren(h("div", { class: "table" }, h("table", null,
      h("thead", null, h("tr", null, ["Market (collateral / loan)", "LLTV", "Oracle price", "Supplied", "Borrowed", "Utilization", "Borrow APY"].map((t) => h("th", null, t)))),
      h("tbody", null, rows))));
  };

  const open = async (id) => {
    current = id;
    renderList();
    detail.replaceChildren(h("p", { class: "faint" }, "Reading the market…"));
    let mk;
    try {
      mk = await loadMarket(id);
    } catch (e) {
      detail.replaceChildren(h("p", { class: "note err" }, errText(e, MORPHO_ABI)));
      return;
    }
    renderList();
    detail.replaceChildren(marketView(env, morpho, iface, mk, out, () => open(id)));
  };

  // Markets from CreateMarket logs.
  const scan = async () => {
    try {
      const logs = await morpho.queryFilter(morpho.filters.CreateMarket(), c.deploy_block || 0, "latest");
      const ids = [...new Set(logs.map((l) => l.args.id))];
      await Promise.all(ids.map((id) => loadMarket(id).catch(() => null)));
      renderList();
    } catch (e) {
      list.replaceChildren(h("p", { class: "note err" }, `Could not read CreateMarket logs: ${errText(e)}`));
    }
  };

  const idIn = input({ label: "market id", hint: "bytes32", placeholder: "0x...", mono: true });
  const add = action("Open", detail, async () => {
    const id = idIn.value.trim();
    if (!/^0x[0-9a-fA-F]{64}$/.test(id)) throw new Error("market id: 32 bytes, 0x and 64 hex digits");
    await open(id.toLowerCase());
  }, "btn sm");

  box.replaceChildren(
    ...[faucetPanel(env, out, () => { if (current) open(current); })].filter(Boolean),
    panel("Markets", list, h("div", { class: "fform arow" }, idIn.wrap, h("div", { class: "factions" }, add))),
    detail,
    panel("Transactions", out),
  );
  env.onAccount(() => { if (current) open(current); });
  await scan();
}

function marketView(env, morpho, iface, mk, out, reload) {
  const { mp, loan, coll } = mk;
  const tuple = [mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv];
  const pos = h("div");
  const me = account(env);
  const state = { supplyShares: 0n, borrowShares: 0n, collateral: 0n };
  const showPos = async () => {
    if (!me) {
      pos.replaceChildren(h("p", { class: "faint sm" }, "Connect a wallet to see your position."));
      return;
    }
    try {
      const r = await morpho.position(mk.id, me);
      Object.assign(state, { supplyShares: r[0], borrowShares: r[1], collateral: r[2] });
      const supplied = toAssetsDown(state.supplyShares, mk.m.totalSupplyAssets, mk.m.totalSupplyShares);
      const borrowed = toAssetsUp(state.borrowShares, mk.m.totalBorrowAssets, mk.m.totalBorrowShares);
      const hl = mk.price === null ? null : health(state.collateral, mk.price, mp.lltv, borrowed);
      pos.replaceChildren(tiles([
        ["supplied", `${fmt(supplied, loan.decimals)} ${loan.symbol}`],
        ["borrowed", `${fmt(borrowed, loan.decimals)} ${loan.symbol}`],
        ["collateral", `${fmt(state.collateral, coll.decimals)} ${coll.symbol}`],
        ["max borrow", hl ? `${fmt(hl.maxBorrow, loan.decimals)} ${loan.symbol}` : "oracle unavailable"],
        ["health factor", hl ? h("b", { class: hl.factor === null ? null : hl.factor < 1.05 ? "vbad" : "vok" }, hl.factor === null ? "no debt" : hl.factor.toFixed(3)) : "oracle unavailable"],
        ["LTV / LLTV", hl && hl.ltv !== null ? `${(hl.ltv * 100).toFixed(2)}% / ${fmt(mp.lltv * 100n, 18, 2)}%` : `- / ${fmt(mp.lltv * 100n, 18, 2)}%`],
      ]));
    } catch (e) {
      pos.replaceChildren(h("p", { class: "note err" }, errText(e, MORPHO_ABI)));
    }
  };
  const ld = async () => loan.decimals, cdd = async () => coll.decimals;
  const send = async (label, fn) => {
    const s = await signerOf(env);
    await runTx(env, out, label, () => fn(morpho.connect(s)), iface);
    reload();
  };
  // An action that pulls `token` from the account: the approval when the
  // allowance is short and the Morpho call, in one wallet transaction.
  const pull = async (label, token, need, fn, args, callLabel) => {
    const calls = [...(await approveCalls(env, token, morpho.target, need, "Morpho")), await callOf(morpho, fn, args, callLabel)];
    await runBatch(env, out, label, calls, iface);
    reload();
  };
  const mkt = `${coll.symbol}/${loan.symbol}`;
  const form =(title, field, btnText, run, note) => panel(title, h("div", { class: "fform" }, field.wrap, h("div", { class: "factions" }, action(btnText, out, run))), note ? h("p", { class: "faint sm" }, note) : null);

  const sup = amountInput("assets", ld, async () => (me ? loan.contract.balanceOf(me) : null));
  const wd = amountInput("assets", ld, async () => toAssetsDown(state.supplyShares, mk.m.totalSupplyAssets, mk.m.totalSupplyShares));
  const br = amountInput("assets", ld);
  const rp = amountInput("assets", ld, async () => toAssetsUp(state.borrowShares, mk.m.totalBorrowAssets, mk.m.totalBorrowShares));
  const sc = amountInput("assets", cdd, async () => (me ? coll.contract.balanceOf(me) : null));
  const wc = amountInput("assets", cdd, async () => state.collateral);

  const forms = h("div", { class: "grid2 aforms" },
    form("Supply", sup, "Supply", async () => {
      const v = await sup.get();
      await pull(`supply ${fmt(v, loan.decimals)} ${loan.symbol}`, loan, v, "supply", [tuple, v, 0n, me, "0x"],
        `Morpho.supply(${mkt}, ${fmt(v, loan.decimals)} ${loan.symbol}, 0 shares, you, 0x)`);
    }, "One wallet transaction: loan token approve (when the allowance is short), then supply."),
    form("Withdraw", wd, "Withdraw", async () => {
      const v = await wd.get();
      const all = v >= toAssetsDown(state.supplyShares, mk.m.totalSupplyAssets, mk.m.totalSupplyShares) && state.supplyShares > 0n;
      // Withdrawing everything goes by shares, so no dust is left behind.
      await send(all ? `withdraw all (${group(state.supplyShares)} shares)` : `withdraw ${fmt(v, loan.decimals)} ${loan.symbol}`,
        (m) => (all ? m.withdraw(tuple, 0n, state.supplyShares, me, me) : m.withdraw(tuple, v, 0n, me, me)));
    }),
    form("Borrow", br, "Borrow", async () => {
      const v = await br.get();
      await send(`borrow ${fmt(v, loan.decimals)} ${loan.symbol}`, (m) => m.borrow(tuple, v, 0n, me, me));
    }, "Needs collateral: the position must stay under LLTV at the oracle price."),
    form("Repay", rp, "Repay", async () => {
      const v = await rp.get();
      const owed = toAssetsUp(state.borrowShares, mk.m.totalBorrowAssets, mk.m.totalBorrowShares);
      const all = v >= owed && state.borrowShares > 0n;
      // Repaying everything goes by shares; interest accrues until the block, so approve a little more.
      const need = all ? owed + owed / 1000n + 1n : v;
      await pull(all ? `repay all (${group(state.borrowShares)} shares)` : `repay ${fmt(v, loan.decimals)} ${loan.symbol}`, loan, need, "repay",
        all ? [tuple, 0n, state.borrowShares, me, "0x"] : [tuple, v, 0n, me, "0x"],
        all ? `Morpho.repay(${mkt}, 0, ${group(state.borrowShares)} shares, you, 0x)` : `Morpho.repay(${mkt}, ${fmt(v, loan.decimals)} ${loan.symbol}, 0 shares, you, 0x)`);
    }, "One wallet transaction: loan token approve (when the allowance is short), then repay."),
    form("Supply collateral", sc, "Supply collateral", async () => {
      const v = await sc.get();
      await pull(`supplyCollateral ${fmt(v, coll.decimals)} ${coll.symbol}`, coll, v, "supplyCollateral", [tuple, v, me, "0x"],
        `Morpho.supplyCollateral(${mkt}, ${fmt(v, coll.decimals)} ${coll.symbol}, you, 0x)`);
    }, "One wallet transaction: collateral token approve (when the allowance is short), then supplyCollateral."),
    form("Withdraw collateral", wc, "Withdraw collateral", async () => {
      const v = await wc.get();
      await send(`withdrawCollateral ${fmt(v, coll.decimals)} ${coll.symbol}`, (m) => m.withdrawCollateral(tuple, v, me, me));
    }),
  );
  showPos();
  return h("div", { class: "mdetail" },
    panel(`${coll.symbol} / ${loan.symbol}`, tiles([
      ["market id", h("span", { class: "mono", title: mk.id }, short(mk.id))],
      ["loan token", h("span", null, `${loan.symbol} `, addrView(env, mp.loanToken))],
      ["collateral token", h("span", null, `${coll.symbol} `, addrView(env, mp.collateralToken))],
      ["oracle", addrView(env, mp.oracle)],
      ["IRM", addrView(env, mp.irm)],
      ["LLTV", `${fmt(mp.lltv * 100n, 18, 2)}%`],
      ["oracle price", mk.price === null ? "unavailable" : `1 ${coll.symbol} = ${fmt(mk.price, 36 + loan.decimals - coll.decimals, 8)} ${loan.symbol}`],
      ["fee", `${fmt(mk.m.fee * 100n, 18, 2)}%`],
    ])),
    panel("Your position", pos),
    forms,
  );
}
