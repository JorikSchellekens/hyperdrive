// Uniswap v4 app: pools from the PoolManager's Initialize logs, swaps
// through the UniversalRouter (V4_SWAP) with Permit2 allowances, and
// liquidity through the PositionManager (modifyLiquidities). Contract
// addresses come from the registry's deployments; a periphery contract
// that is not deployed yet turns its part of the page off.
//
// Permit2 signatures (permit, PERMIT2_PERMIT) need a secp256k1 key, which a
// Starknet account does not have (eip1193.js), so allowances go through
// Permit2.approve calls. A swap or a mint is one wallet transaction
// (wallet_sendCalls): the approvals still missing, then the action.

import { Contract, Interface, MaxUint256 } from "ethers";
import {
  h, ethersOf, signerOf, account, fmt, panel, input, select, amountInput, runTx, runBatch, callOf, action, errText, tokenInfo, addrView, short, group, fmtPlain,
} from "./common.js";
import { faucetPanel } from "./faucet.js";
import * as V4 from "./v4.js";

const KEY = "(address currency0, address currency1, uint24 fee, int24 tickSpacing, address hooks)";
const PM_ABI = [
  "event Initialize(bytes32 indexed id, address indexed currency0, address indexed currency1, uint24 fee, int24 tickSpacing, address hooks, uint160 sqrtPriceX96, int24 tick)",
  "event Swap(bytes32 indexed id, address indexed sender, int128 amount0, int128 amount1, uint160 sqrtPriceX96, uint128 liquidity, int24 tick, uint24 fee)",
];
const STATE_VIEW_ABI = [
  "function getSlot0(bytes32 poolId) view returns (uint160 sqrtPriceX96, int24 tick, uint24 protocolFee, uint24 lpFee)",
  "function getLiquidity(bytes32 poolId) view returns (uint128)",
];
const QUOTER_ABI = [`function quoteExactInputSingle((${KEY} poolKey, bool zeroForOne, uint128 exactAmount, bytes hookData) params) returns (uint256 amountOut, uint256 gasEstimate)`];
const ROUTER_ABI = [
  "function execute(bytes commands, bytes[] inputs, uint256 deadline) payable",
  "error V4TooLittleReceived(uint256 minAmountOutReceived, uint256 amountReceived)",
  "error TransactionDeadlinePassed()",
  "error ExecutionFailed(uint256 commandIndex, bytes message)",
];
const POSM_ABI = [
  "function modifyLiquidities(bytes unlockData, uint256 deadline) payable",
  `function getPoolAndPositionInfo(uint256 tokenId) view returns (${KEY} poolKey, uint256 info)`,
  "function getPositionLiquidity(uint256 tokenId) view returns (uint128)",
  "function ownerOf(uint256) view returns (address)",
  "event Transfer(address indexed from, address indexed to, uint256 indexed id)",
  "error MaximumAmountExceeded(uint128 maximumAmount, uint128 amountRequested)",
  "error MinimumAmountInsufficient(uint128 minimumAmount, uint128 amountReceived)",
  "error DeadlinePassed(uint256 deadline)",
];
const PERMIT2_ABI = [
  "function allowance(address user, address token, address spender) view returns (uint160 amount, uint48 expiration, uint48 nonce)",
  "function approve(address token, address spender, uint160 amount, uint48 expiration)",
  "error AllowanceExpired(uint256 deadline)",
  "error InsufficientAllowance(uint256 amount)",
];
const MAX160 = (1n << 160n) - 1n;
const ERRORS = new Interface([...ROUTER_ABI, ...POSM_ABI, ...PERMIT2_ABI].filter((x) => x.startsWith("error")));

const PARTS = [
  ["poolManager", "PoolManager", "pools, swaps and liquidity all run here"],
  ["permit2", "Permit2", "token allowances for the router and the PositionManager"],
  ["router", "UniversalRouter v2", "swaps"],
  ["positionManager", "PositionManager", "adding and removing liquidity"],
  ["stateView", "StateView", "current price and liquidity of each pool"],
  ["quoter", "V4Quoter", "swap quotes"],
];

export async function mount(box, env) {
  const u = env.cfg.uniswap;
  const p = ethersOf(env);
  const out = h("div", { class: "txlist" });
  const status = h("div", { class: "table" }, h("table", null,
    h("thead", null, h("tr", null, ["Contract", "Used for", "EVM address", "Status"].map((t) => h("th", null, t)))),
    h("tbody", null, PARTS.map(([k, name, use]) => {
      const c = u[k];
      return h("tr", null, h("td", null, c && c.slug ? h("a", { href: `/contracts/${c.slug}/` }, name) : name), h("td", { class: "faint" }, use),
        h("td", null, c && c.evm ? addrView(env, c.evm, `${name} address`) : h("span", { class: "faint" }, "-")),
        h("td", null, c && c.evm ? h("span", { class: "pill ok" }, "deployed") : h("span", { class: "pill" }, "not deployed yet")));
    }))));

  if (!u.poolManager || !u.poolManager.evm) {
    box.replaceChildren(panel("Contracts", status), h("div", { class: "empty" }, "The PoolManager is not deployed on this network yet."));
    return;
  }
  const pm = new Contract(u.poolManager.evm, PM_ABI, p);
  const sv = u.stateView ? new Contract(u.stateView.evm, STATE_VIEW_ABI, p) : null;
  const pools = new Map();
  let sel = null;
  const list = h("div", null, h("p", { class: "faint" }, "Reading Initialize logs…"));
  const swapBox = h("div");
  const liqBox = h("div");
  const posBox = h("div");

  const loadPools = async () => {
    const from = u.poolManager.deploy_block || 0;
    const logs = await pm.queryFilter(pm.filters.Initialize(), from, "latest");
    for (const l of logs) {
      const a = l.args;
      const key = { currency0: a.currency0, currency1: a.currency1, fee: Number(a.fee), tickSpacing: Number(a.tickSpacing), hooks: a.hooks };
      pools.set(a.id, { id: a.id, key, sqrtP: a.sqrtPriceX96, tick: Number(a.tick), liquidity: null, source: "Initialize", block: l.blockNumber });
    }
    if (!pools.size) return;
    // Current price: StateView when deployed, else the latest Swap log.
    if (sv) {
      await Promise.all([...pools.values()].map(async (pl) => {
        try {
          const [s0, liq] = await Promise.all([sv.getSlot0(pl.id), sv.getLiquidity(pl.id)]);
          Object.assign(pl, { sqrtP: s0[0], tick: Number(s0[1]), liquidity: liq, source: "StateView" });
        } catch (e) { /* keep the Initialize values */ }
      }));
    } else {
      const swaps = await pm.queryFilter(pm.filters.Swap(), from, "latest").catch(() => []);
      for (const s of swaps) {
        const pl = pools.get(s.args.id);
        if (pl) Object.assign(pl, { sqrtP: s.args.sqrtPriceX96, tick: Number(s.args.tick), liquidity: s.args.liquidity, source: `Swap log, block ${group(s.blockNumber)}` });
      }
    }
    await Promise.all([...pools.values()].map(async (pl) => {
      [pl.t0, pl.t1] = await Promise.all([currencyInfo(env, pl.key.currency0), currencyInfo(env, pl.key.currency1)]);
    }));
  };

  const renderPools = () => {
    if (!pools.size) {
      list.replaceChildren(h("div", { class: "empty" }, "No pools yet. PoolManager.initialize has not been called on this deployment."));
      return;
    }
    list.replaceChildren(h("div", { class: "table" }, h("table", null,
      h("thead", null, h("tr", null, ["Pool", "Fee", "Tick spacing", "Hooks", "Price", "Tick", "Liquidity"].map((t) => h("th", null, t)))),
      h("tbody", null, [...pools.values()].map((pl) => h("tr", { class: sel === pl.id ? "sel" : null },
        h("td", null, h("button", { type: "button", class: "lnk", onclick: () => choose(pl.id) }, `${pl.t0.symbol} / ${pl.t1.symbol}`), h("div", { class: "mono faint sm", title: pl.id }, short(pl.id))),
        h("td", { class: "num" }, `${(pl.key.fee / 10000).toFixed(2)}%`),
        h("td", { class: "num" }, String(pl.key.tickSpacing)),
        h("td", null, pl.key.hooks === V4.ZERO ? h("span", { class: "faint" }, "none") : addrView(env, pl.key.hooks, "hooks address")),
        h("td", { class: "num", title: `from ${pl.source}` }, `1 ${pl.t0.symbol} = ${fmtNum(V4.price(pl.sqrtP, pl.t0.decimals, pl.t1.decimals))} ${pl.t1.symbol}`),
        h("td", { class: "num" }, String(pl.tick)),
        h("td", { class: "num" }, pl.liquidity === null ? h("span", { class: "faint", title: "needs StateView" }, "-") : group(pl.liquidity)),
      ))))), h("p", { class: "faint sm" }, sv ? "Price, tick and liquidity from StateView." : "StateView is not deployed: price and tick come from the latest Swap log, else the Initialize log."));
  };

  const choose = (id) => {
    sel = id;
    renderPools();
    const pl = pools.get(id);
    swapBox.replaceChildren(swapForm(env, u, pl, out));
    liqBox.replaceChildren(liquidityForm(env, u, pl, out));
  };

  box.replaceChildren(
    panel("Contracts", status),
    ...[faucetPanel(env, out)].filter(Boolean),
    panel("Pools", list),
    h("div", { class: "grid2 aforms" }, panel("Swap", swapBox), panel("Add liquidity", liqBox)),
    panel("Your positions", posBox),
    panel("Transactions", out),
  );
  const idle = (b, text) => b.replaceChildren(h("p", { class: "faint sm" }, text));
  idle(swapBox, u.router ? "Choose a pool above." : "UniversalRouter v2 is not deployed yet: swaps open once it is.");
  idle(liqBox, u.positionManager ? "Choose a pool above." : "The PositionManager is not deployed yet: liquidity opens once it is.");
  try {
    await loadPools();
    renderPools();
    if (pools.size === 1) choose([...pools.keys()][0]);
  } catch (e) {
    list.replaceChildren(h("p", { class: "note err" }, `Could not read pools: ${errText(e)}`));
  }
  const showPositions = () => positions(env, u, posBox, out, pools, showPositions);
  env.onAccount(() => { showPositions(); if (sel) choose(sel); });
  showPositions();
}

function fmtNum(x) {
  if (!isFinite(x)) return "-";
  if (x === 0) return "0";
  if (x >= 1e6 || x < 1e-6) return x.toExponential(4);
  return x.toPrecision(6).replace(/\.?0+$/, "");
}

/// Token info for a v4 currency; address 0 is the chain's native value (the
/// registry's value token on Starknet, STRK by default).
async function currencyInfo(env, addr) {
  if (addr === V4.ZERO) return { address: V4.ZERO, symbol: "STRK", name: "native STRK (value token)", decimals: 18, native: true };
  return tokenInfo(env, addr);
}

/// The approvals a spender needs to pull `amount` of `token` through
/// Permit2, read from the current allowances: ERC20 -> Permit2 (unlimited,
/// once per token) and Permit2 -> spender (amount, 30 days). [] when both
/// already cover it. They go in the same transaction as the action.
async function permit2Calls(env, u, token, spender, spenderName, amount) {
  if (token.native) return [];
  const me = account(env);
  const p2 = u.permit2.evm;
  const permit2 = new Contract(p2, PERMIT2_ABI, ethersOf(env));
  const [erc, [amt, exp]] = await Promise.all([token.contract.allowance(me, p2), permit2.allowance(me, token.address, spender)]);
  const calls = [];
  if (erc < amount) calls.push(await callOf(token.contract, "approve", [p2, MaxUint256], `${token.symbol}.approve(Permit2, unlimited)`));
  const now = BigInt(Math.floor(Date.now() / 1000));
  if (!(amt >= amount && exp > now + 600n)) {
    calls.push(await callOf(permit2, "approve", [token.address, spender, amount > MAX160 ? MAX160 : amount, now + 30n * 86400n],
      `Permit2.approve(${token.symbol}, ${spenderName}, ${fmt(amount, token.decimals)} ${token.symbol}, 30 days)`));
  }
  return calls;
}

function deadline() {
  return BigInt(Math.floor(Date.now() / 1000) + 20 * 60);
}

function swapForm(env, u, pl, out) {
  if (!u.router) return h("p", { class: "faint sm" }, "UniversalRouter v2 is not deployed yet: swaps open once it is.");
  if (!u.permit2) return h("p", { class: "faint sm" }, "Permit2 is not deployed: the router cannot pull tokens.");
  const p = ethersOf(env);
  const router = new Contract(u.router.evm, ROUTER_ABI, p);
  const quoter = u.quoter ? new Contract(u.quoter.evm, QUOTER_ABI, p) : null;
  const dir = select("direction", [["01", `${pl.t0.symbol} -> ${pl.t1.symbol}`], ["10", `${pl.t1.symbol} -> ${pl.t0.symbol}`]]);
  const zf = () => dir.el.value === "01";
  const tin = () => (zf() ? pl.t0 : pl.t1), tout = () => (zf() ? pl.t1 : pl.t0);
  const amt = amountInput("amount in", async () => tin().decimals, async () => (tin().native || !account(env) ? null : tin().contract.balanceOf(account(env))));
  const slip = input({ label: "slippage", hint: "%", value: "0.5" });
  const min = amountInput("minimum out", async () => tout().decimals);
  const quoteNote = h("div", { class: "note" });
  let t;
  const quote = () => {
    clearTimeout(t);
    t = setTimeout(async () => {
      quoteNote.replaceChildren();
      let v;
      try {
        v = await amt.get();
      } catch (e) {
        return;
      }
      if (!quoter) {
        const est = V4.price(pl.sqrtP, pl.t0.decimals, pl.t1.decimals);
        quoteNote.replaceChildren(h("span", { class: "faint" }, `V4Quoter is not deployed: at the current price (no fee, no price impact) about ${fmtNum((Number(v) / 10 ** tin().decimals) * (zf() ? est : 1 / est))} ${tout().symbol}. Set the minimum out yourself.`));
        return;
      }
      try {
        const [o] = await quoter.quoteExactInputSingle.staticCall([V4.keyTupleOf(pl.key), zf(), v, "0x"]);
        const bps = BigInt(Math.round(Number(slip.value || "0") * 100));
        const m = (o * (10000n - bps)) / 10000n;
        min.value = fmtPlain(m, tout().decimals);
        quoteNote.replaceChildren(h("span", { class: "faint" }, "quote "), h("b", null, `${fmt(o, tout().decimals)} ${tout().symbol}`), h("span", { class: "faint" }, ` (V4Quoter); minimum out set with ${slip.value}% slippage`));
      } catch (e) {
        quoteNote.replaceChildren(h("span", { class: "vbad" }, `quote failed: ${errText(e, ERRORS)}`));
      }
    }, 350);
  };
  amt.el.addEventListener("input", quote);
  slip.el.addEventListener("input", quote);
  dir.el.addEventListener("change", quote);
  const go = action("Swap", out, async () => {
    const v = await amt.get();
    const m = min.value.trim() ? await min.get() : 0n;
    const me = account(env);
    if (!me) throw new Error("connect a wallet first");
    const a = tin();
    const { commands, inputs } = V4.swapExactInSingle(pl.key, zf(), v, m);
    const calls = [...(await permit2Calls(env, u, a, u.router.evm, "UniversalRouter", v)),
      await callOf(router, "execute", [commands, inputs, deadline()], `UniversalRouter.execute(V4_SWAP: ${fmt(v, a.decimals)} ${a.symbol} -> at least ${fmt(m, tout().decimals)} ${tout().symbol})`, a.native ? v : 0n)];
    await runBatch(env, out, `swap ${fmt(v, a.decimals)} ${a.symbol} for at least ${fmt(m, tout().decimals)} ${tout().symbol}`, calls, ERRORS);
  });
  return h("div", { class: "fform" }, h("p", { class: "sm" }, h("b", null, `${pl.t0.symbol} / ${pl.t1.symbol}`), h("span", { class: "faint" }, ` fee ${(pl.key.fee / 10000).toFixed(2)}%`)),
    dir.wrap, amt.wrap, quoteNote, slip.wrap, min.wrap, h("div", { class: "factions" }, go),
    h("p", { class: "faint sm" }, "UniversalRouter V4_SWAP: SWAP_EXACT_IN_SINGLE, SETTLE_ALL, TAKE_ALL. One wallet transaction: the approvals still missing (the token to Permit2, Permit2 to the router) run first, then the swap."));
}

function liquidityForm(env, u, pl, out) {
  if (!u.positionManager) return h("p", { class: "faint sm" }, "The PositionManager is not deployed yet: liquidity opens once it is.");
  if (!u.permit2) return h("p", { class: "faint sm" }, "Permit2 is not deployed: the PositionManager cannot pull tokens.");
  const posm = new Contract(u.positionManager.evm, POSM_ABI, ethersOf(env));
  const sp = pl.key.tickSpacing;
  const lo = input({ label: "tick lower", hint: `multiple of ${sp}`, value: String(V4.minUsableTick(sp)) });
  const hi = input({ label: "tick upper", hint: `multiple of ${sp}`, value: String(V4.maxUsableTick(sp)) });
  const a0 = amountInput(`${pl.t0.symbol} amount`, async () => pl.t0.decimals);
  const a1 = amountInput(`${pl.t1.symbol} amount`, async () => pl.t1.decimals);
  const slip = input({ label: "slippage", hint: "%", value: "0.5" });
  const plan = h("div", { class: "note" });
  const compute = async () => {
    const tl = Number(lo.value), tu = Number(hi.value);
    if (!Number.isInteger(tl) || !Number.isInteger(tu) || tl % sp || tu % sp || tl >= tu || tl < V4.MIN_TICK || tu > V4.MAX_TICK) throw new Error(`ticks: integers, multiples of ${sp}, lower < upper, within +-887272`);
    const v0 = a0.value.trim() ? await a0.get() : 0n, v1 = a1.value.trim() ? await a1.get() : 0n;
    const sa = V4.sqrtPriceAtTick(tl), sb = V4.sqrtPriceAtTick(tu);
    const L = V4.liquidityForAmounts(pl.sqrtP, sa, sb, v0, v1);
    if (L === 0n) throw new Error("these amounts give no liquidity in this range");
    const [u0, u1] = V4.amountsForLiquidity(pl.sqrtP, sa, sb, L, true);
    const bps = BigInt(Math.round(Number(slip.value || "0") * 100));
    return { tl, tu, L, u0, u1, max0: (u0 * (10000n + bps)) / 10000n + 1n, max1: (u1 * (10000n + bps)) / 10000n + 1n };
  };
  const show = async () => {
    try {
      const c = await compute();
      plan.replaceChildren(h("span", null, `liquidity ${group(c.L)}: uses ${fmt(c.u0, pl.t0.decimals)} ${pl.t0.symbol} and ${fmt(c.u1, pl.t1.decimals)} ${pl.t1.symbol} at the current price`));
    } catch (e) {
      plan.replaceChildren(h("span", { class: "faint" }, e.message));
    }
  };
  for (const f of [lo, hi, a0, a1, slip]) f.el.addEventListener("input", show);
  const go = action("Add liquidity", out, async () => {
    const c = await compute();
    const me = account(env);
    if (!me) throw new Error("connect a wallet first");
    const data = V4.mintPosition(pl.key, c.tl, c.tu, c.L, c.max0, c.max1, me);
    const calls = [
      ...(await permit2Calls(env, u, pl.t0, u.positionManager.evm, "PositionManager", c.max0)),
      ...(await permit2Calls(env, u, pl.t1, u.positionManager.evm, "PositionManager", c.max1)),
      await callOf(posm, "modifyLiquidities", [data, deadline()], `PositionManager.modifyLiquidities(MINT_POSITION [${c.tl}, ${c.tu}], SETTLE_PAIR)`, pl.t0.native ? c.max0 : 0n),
    ];
    await runBatch(env, out, `mint position [${c.tl}, ${c.tu}] liquidity ${group(c.L)}`, calls, ERRORS);
  });
  return h("div", { class: "fform" }, h("p", { class: "sm" }, h("b", null, `${pl.t0.symbol} / ${pl.t1.symbol}`), h("span", { class: "faint" }, ` current tick ${pl.tick}; defaults are the full range`)),
    h("div", { class: "grid2" }, lo.wrap, hi.wrap), h("div", { class: "grid2" }, a0.wrap, a1.wrap), slip.wrap, plan, h("div", { class: "factions" }, go),
    h("p", { class: "faint sm" }, "PositionManager modifyLiquidities: MINT_POSITION, SETTLE_PAIR. One wallet transaction: the approvals still missing (each token to Permit2, Permit2 to the PositionManager) run first, then the mint."));
}

async function positions(env, u, box, out, pools, reload) {
  if (!u.positionManager) {
    box.replaceChildren(h("p", { class: "faint sm" }, "The PositionManager is not deployed yet."));
    return;
  }
  const me = account(env);
  if (!me) {
    box.replaceChildren(h("p", { class: "faint sm" }, "Connect a wallet to see your positions."));
    return;
  }
  box.replaceChildren(h("p", { class: "faint" }, "Reading Transfer logs of the PositionManager…"));
  const posm = new Contract(u.positionManager.evm, POSM_ABI, ethersOf(env));
  try {
    const logs = await posm.queryFilter(posm.filters.Transfer(null, me), u.positionManager.deploy_block || 0, "latest");
    const ids = [...new Set(logs.map((l) => l.args.id))];
    const rows = [];
    for (const id of ids) {
      const owner = await posm.ownerOf(id).catch(() => null);
      if (!owner || owner.toLowerCase() !== me.toLowerCase()) continue;
      const [[key, info], L] = await Promise.all([posm.getPoolAndPositionInfo(id), posm.getPositionLiquidity(id)]);
      const k = { currency0: key[0], currency1: key[1], fee: Number(key[2]), tickSpacing: Number(key[3]), hooks: key[4] };
      const pi = V4.positionInfo(info);
      const pl = pools.get(V4.poolId(k));
      const [t0, t1] = pl ? [pl.t0, pl.t1] : await Promise.all([currencyInfo(env, k.currency0), currencyInfo(env, k.currency1)]);
      let amounts = "-";
      if (pl) {
        const [x, y] = V4.amountsForLiquidity(pl.sqrtP, V4.sqrtPriceAtTick(pi.tickLower), V4.sqrtPriceAtTick(pi.tickUpper), L);
        amounts = `${fmt(x, t0.decimals)} ${t0.symbol} + ${fmt(y, t1.decimals)} ${t1.symbol}`;
      }
      const pct = input({ label: "remove", hint: "%", value: "100" });
      const rm = action("Remove", out, async () => {
        const n = Number(pct.value);
        if (!(n > 0 && n <= 100)) throw new Error("remove: a percentage above 0, at most 100");
        const all = n === 100;
        const part = all ? L : (L * BigInt(Math.round(n * 100))) / 10000n;
        const data = V4.removeLiquidity(k, id, part, 0n, 0n, me, all);
        const s = await signerOf(env);
        await runTx(env, out, all ? `burn position #${id}` : `remove ${n}% of position #${id}`, () => posm.connect(s).modifyLiquidities(data, deadline()), ERRORS);
        reload();
      }, "btn sm");
      rows.push(h("tr", null, h("td", null, `#${id}`), h("td", null, `${t0.symbol} / ${t1.symbol}`), h("td", { class: "num" }, `[${pi.tickLower}, ${pi.tickUpper}]`),
        h("td", { class: "num" }, group(L)), h("td", null, amounts), h("td", null, h("div", { class: "fform arow" }, pct.wrap, h("div", { class: "factions" }, rm)))));
    }
    box.replaceChildren(rows.length
      ? h("div", { class: "table" }, h("table", null, h("thead", null, h("tr", null, ["Id", "Pool", "Ticks", "Liquidity", "Amounts now", ""].map((t) => h("th", null, t)))), h("tbody", null, rows)),
        h("p", { class: "faint sm" }, "Remove: DECREASE_LIQUIDITY (or BURN_POSITION at 100%) and TAKE_PAIR to your account. Minimum amounts are 0."))
      : h("p", { class: "faint sm" }, "No positions."));
  } catch (e) {
    box.replaceChildren(h("p", { class: "note err" }, errText(e)));
  }
}
