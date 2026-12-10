// Uniswap v4 app: everything read from the chain. Pools from the
// PoolManager's Initialize logs with price and liquidity from StateView,
// pool statistics from Swap and ModifyLiquidity logs (pooled tokens, 24 h
// volume and fees), quotes from the V4Quoter over direct and two-pool
// routes, and positions from the PositionManager's Transfer logs with fees
// owed from StateView. No number here is estimated: what cannot be read is
// left null and shown as such.

import { Contract, Interface, toBeHex, getAddress } from "ethers";
import { ethersOf, account, short } from "./common.js";
import { batchOf, tokenInfoB } from "./morpho-batch.js";
import * as V4 from "./v4.js";

const KEY = "(address currency0, address currency1, uint24 fee, int24 tickSpacing, address hooks)";
const PATHKEYS = "(address intermediateCurrency, uint24 fee, int24 tickSpacing, address hooks, bytes hookData)[]";
export const PM_ABI = [
  "event Initialize(bytes32 indexed id, address indexed currency0, address indexed currency1, uint24 fee, int24 tickSpacing, address hooks, uint160 sqrtPriceX96, int24 tick)",
  "event Swap(bytes32 indexed id, address indexed sender, int128 amount0, int128 amount1, uint160 sqrtPriceX96, uint128 liquidity, int24 tick, uint24 fee)",
  "event ModifyLiquidity(bytes32 indexed id, address indexed sender, int24 tickLower, int24 tickUpper, int256 liquidityDelta, bytes32 salt)",
];
const STATE_VIEW_ABI = [
  "function getSlot0(bytes32 poolId) view returns (uint160 sqrtPriceX96, int24 tick, uint24 protocolFee, uint24 lpFee)",
  "function getLiquidity(bytes32 poolId) view returns (uint128)",
  "function getPositionInfo(bytes32 poolId, address owner, int24 tickLower, int24 tickUpper, bytes32 salt) view returns (uint128 liquidity, uint256 feeGrowthInside0LastX128, uint256 feeGrowthInside1LastX128)",
  "function getFeeGrowthInside(bytes32 poolId, int24 tickLower, int24 tickUpper) view returns (uint256 feeGrowthInside0X128, uint256 feeGrowthInside1X128)",
];
const QUOTER_ABI = [
  `function quoteExactInputSingle((${KEY} poolKey, bool zeroForOne, uint128 exactAmount, bytes hookData) params) returns (uint256 amountOut, uint256 gasEstimate)`,
  `function quoteExactOutputSingle((${KEY} poolKey, bool zeroForOne, uint128 exactAmount, bytes hookData) params) returns (uint256 amountIn, uint256 gasEstimate)`,
  `function quoteExactInput((address exactCurrency, ${PATHKEYS} path, uint128 exactAmount) params) returns (uint256 amountOut, uint256 gasEstimate)`,
  `function quoteExactOutput((address exactCurrency, ${PATHKEYS} path, uint128 exactAmount) params) returns (uint256 amountIn, uint256 gasEstimate)`,
];
export const ROUTER_ABI = [
  "function execute(bytes commands, bytes[] inputs, uint256 deadline) payable",
  "error V4TooLittleReceived(uint256 minAmountOutReceived, uint256 amountReceived)",
  "error V4TooMuchRequested(uint256 maxAmountInRequested, uint256 amountRequested)",
  "error TransactionDeadlinePassed()",
  "error ExecutionFailed(uint256 commandIndex, bytes message)",
];
export const POSM_ABI = [
  "function modifyLiquidities(bytes unlockData, uint256 deadline) payable",
  `function initializePool(${KEY} key, uint160 sqrtPriceX96) payable returns (int24)`,
  `function getPoolAndPositionInfo(uint256 tokenId) view returns (${KEY} poolKey, uint256 info)`,
  "function getPositionLiquidity(uint256 tokenId) view returns (uint128)",
  "function ownerOf(uint256) view returns (address)",
  "event Transfer(address indexed from, address indexed to, uint256 indexed id)",
  "error MaximumAmountExceeded(uint128 maximumAmount, uint128 amountRequested)",
  "error MinimumAmountInsufficient(uint128 minimumAmount, uint128 amountReceived)",
  "error DeadlinePassed(uint256 deadline)",
  "error NotApproved(address caller)",
];
export const PERMIT2_ABI = [
  "function allowance(address user, address token, address spender) view returns (uint160 amount, uint48 expiration, uint48 nonce)",
  "function approve(address token, address spender, uint160 amount, uint48 expiration)",
  "error AllowanceExpired(uint256 deadline)",
  "error InsufficientAllowance(uint256 amount)",
];
const PM_ERRORS = [
  "error PoolNotInitialized()", "error PoolAlreadyInitialized()", "error TickSpacingTooLarge(int24 tickSpacing)", "error TickSpacingTooSmall(int24 tickSpacing)",
  "error CurrenciesOutOfOrderOrEqual(address currency0, address currency1)", "error PriceLimitAlreadyExceeded(uint160 sqrtPriceCurrentX96, uint160 sqrtPriceLimitX96)",
  "error SwapAmountCannotBeZero()", "error NonzeroNativeValue()", "error CurrencyNotSettled()", "error TicksMisordered(int24 tickLower, int24 tickUpper)",
  "error TickLowerOutOfBounds(int24 tickLower)", "error TickUpperOutOfBounds(int24 tickUpper)", "error TickLiquidityOverflow(int24 tick)", "error NotEnoughLiquidity(bytes32 poolId)",
  "error QuoteSwap(uint256 amount)", "error UnexpectedRevertBytes(bytes revertData)", "error DeltaNotNegative(address currency)", "error DeltaNotPositive(address currency)",
];
export const ERRORS = new Interface([...ROUTER_ABI, ...POSM_ABI, ...PERMIT2_ABI, ...PM_ERRORS].filter((x) => x.startsWith("error")));
const MAX160 = (1n << 160n) - 1n;

/// The pool's fee in hundredths of a bip as a percentage label.
export function feeLabel(fee) {
  if (fee === V4.DYNAMIC_FEE) return "dynamic";
  const pct = fee / 10000;
  return `${pct.toFixed(Math.max(2, (String(pct).split(".")[1] || "").length))}%`;
}

const abs = (v) => Number(v < 0n ? -v : v);

/// The side (0 or 1) whose token values a pool is shown in: test USD when the
/// pool has it (the closest to a dollar figure here), else token1.
export function quoteSide(pl) {
  const usd = (t) => t && (t.slug === "test-usd" || /USD/.test(t.symbol || ""));
  return usd(pl.t0) && !usd(pl.t1) ? 0 : 1;
}

/// A pool's price as quote token per other token (a float), at sqrtP.
export function quotePrice(pl, sqrtP = pl.sqrtP) {
  const p = V4.price(sqrtP, pl.t0.decimals, pl.t1.decimals); // token1 per token0
  return quoteSide(pl) === 1 ? p : 1 / p;
}

/// Amounts of token0 and token1 as one figure in the quote token (float), at the pool's price.
export function valueQ(pl, a0, a1) {
  if (a0 === null || a1 === null || a0 === undefined || pl.sqrtP === null) return null;
  const q = quoteSide(pl);
  const x0 = Number(a0) / 10 ** pl.t0.decimals, x1 = Number(a1) / 10 ** pl.t1.decimals;
  const p = quotePrice(pl);
  return q === 1 ? x1 + x0 * p : x0 + x1 * p;
}

export class Store {
  constructor(env) {
    this.env = env;
    this.u = env.cfg.uniswap;
    const p = ethersOf(env);
    const u = this.u;
    this.p = p;
    // Reads go through the page's Multicall3 batch runner (morpho-batch.js):
    // the calls of one step of a view are one eth_call.
    const r = batchOf(env);
    this.pm = new Contract(u.poolManager.evm, PM_ABI, r);
    this.sv = u.stateView ? new Contract(u.stateView.evm, STATE_VIEW_ABI, r) : null;
    this.quoter = u.quoter ? new Contract(u.quoter.evm, QUOTER_ABI, r) : null;
    this.router = u.router ? new Contract(u.router.evm, ROUTER_ABI, r) : null;
    this.posm = u.positionManager ? new Contract(u.positionManager.evm, POSM_ABI, r) : null;
    this.permit2 = u.permit2 ? new Contract(u.permit2.evm, PERMIT2_ABI, r) : null;
    this.pools = new Map();
    this.extra = new Map(); // tokens the user pasted by address
    this.blocks = new Map(); // block number -> timestamp promise
    this.poolsP = null;
    this.eventsP = null;
  }

  // ---------------------------------------------------------- currencies

  /// Token info for a v4 currency. Address 0 is the chain's native value (the
  /// registry's value token, STRK). A native token link (STRK as an ERC20) is
  /// labelled "(ERC20)" where its symbol would read the same as the native value.
  async currency(addr) {
    addr = getAddress(addr);
    if (addr === V4.ZERO) return { address: V4.ZERO, symbol: "STRK", label: "STRK", name: "Starknet Token, native value (msg.value)", decimals: 18, native: true };
    const link = (this.u.tokens || []).find((t) => t.evm.toLowerCase() === addr.toLowerCase());
    const t = await tokenInfoB(this.env, addr);
    const label = link && link.native_link && t.symbol === "STRK" ? "STRK (ERC20)" : t.symbol;
    return { ...t, label, link: link && link.native_link ? link.native_link : null, slug: link ? link.slug : null };
  }

  /// Every token the selectors offer: tUSD, native STRK, the native links, the pools' currencies and pasted ones.
  async tokenList() {
    const addrs = new Map();
    const add = (a) => addrs.set(a.toLowerCase(), a);
    for (const t of this.u.tokens || []) if (t.slug) add(t.evm);
    add(V4.ZERO);
    for (const t of this.u.tokens || []) if (!t.slug) add(t.evm);
    try {
      for (const pl of (await this.loadPools()).values()) { add(pl.key.currency0); add(pl.key.currency1); }
    } catch (e) { /* the list still has the configured tokens */ }
    for (const a of this.extra.keys()) add(a);
    const out = await Promise.all([...addrs.values()].map((a) => this.currency(a).catch(() => null)));
    return out.filter(Boolean);
  }

  /// tUSD, when the page knows it: { token, faucet: bool }.
  async testUsd() {
    const t = (this.u.tokens || []).find((x) => x.slug === "test-usd");
    return t ? this.currency(t.evm) : null;
  }

  async balance(token, who = account(this.env)) {
    if (!who) return null;
    if (token.native) return this.p.getBalance(who);
    return token.contract.balanceOf(who);
  }

  // ---------------------------------------------------------- pools

  loadPools(force) {
    if (!this.poolsP || force) {
      this.poolsP = this.readPools();
      this.poolsP.catch(() => { this.poolsP = null; });
    }
    return this.poolsP;
  }

  async readPools() {
    const from = this.u.poolManager.deploy_block || 0;
    const logs = await this.pm.queryFilter(this.pm.filters.Initialize(), from, "latest");
    const pools = new Map();
    for (const l of logs) {
      const a = l.args;
      const key = { currency0: getAddress(a.currency0), currency1: getAddress(a.currency1), fee: Number(a.fee), tickSpacing: Number(a.tickSpacing), hooks: getAddress(a.hooks) };
      const old = this.pools.get(a.id);
      pools.set(a.id, { id: a.id, key, sqrtP: a.sqrtPriceX96, initSqrtP: a.sqrtPriceX96, tick: Number(a.tick), liquidity: null, lpFee: key.fee === V4.DYNAMIC_FEE ? null : key.fee,
        createdBlock: l.blockNumber, createdTx: l.transactionHash, stats: old ? old.stats : null });
    }
    // Tokens, price and liquidity of every pool in one step (one batch).
    await Promise.all([...pools.values()].map(async (pl) => {
      const [t0, t1, s0, liq] = await Promise.all([this.currency(pl.key.currency0), this.currency(pl.key.currency1),
        this.sv ? this.sv.getSlot0(pl.id) : null, this.sv ? this.sv.getLiquidity(pl.id) : null]);
      Object.assign(pl, { t0, t1 });
      if (s0) Object.assign(pl, { sqrtP: s0[0], tick: Number(s0[1]), lpFee: Number(s0[3]), liquidity: liq });
    }));
    this.pools = pools;
    return pools;
  }

  /// Pools of a currency pair, any fee tier.
  poolsOf(a, b) {
    const [c0, c1] = V4.sortCurrencies(getAddress(a), getAddress(b));
    return [...this.pools.values()].filter((pl) => pl.key.currency0 === c0 && pl.key.currency1 === c1);
  }

  // ---------------------------------------------------------- events and statistics

  loadEvents(force) {
    if (!this.eventsP || force) {
      this.eventsP = this.readEvents();
      this.eventsP.catch(() => { this.eventsP = null; });
    }
    return this.eventsP;
  }

  async blockTime(n) {
    if (!this.blocks.has(n)) {
      const p = this.p.getBlock(n).then((b) => (b ? Number(b.timestamp) : null));
      p.catch(() => this.blocks.delete(n));
      this.blocks.set(n, p);
    }
    return this.blocks.get(n);
  }

  /// The first block at or after `ts` in [lo, hi] (binary search on block timestamps).
  async blockAt(ts, lo, hi) {
    if ((await this.blockTime(lo)) >= ts) return lo;
    while (hi - lo > 1) {
      const mid = Math.floor((lo + hi) / 2);
      if ((await this.blockTime(mid)) >= ts) hi = mid; else lo = mid;
    }
    return hi;
  }

  async readEvents() {
    const pools = await this.loadPools();
    const from = this.u.poolManager.deploy_block || 0;
    const [swaps, mods, head] = await Promise.all([
      this.pm.queryFilter(this.pm.filters.Swap(), from, "latest"),
      this.pm.queryFilter(this.pm.filters.ModifyLiquidity(), from, "latest"),
      this.p.getBlock("latest"),
    ]);
    const now = Number(head.timestamp);
    const since = await this.blockAt(now - 86400, from, head.number);
    this.blocks.set(head.number, Promise.resolve(now));
    for (const pl of pools.values()) {
      pl.q = quoteSide(pl);
      pl.stats = { ranges: new Map(), swaps: [], vol0: 0n, vol1: 0n, fees0: 0n, fees1: 0n, volQ: 0, feesQ: 0, n24: 0, pooled0: null, pooled1: null, head: head.number };
    }
    // Logs of each pool in chain order, so a ModifyLiquidity log is priced at
    // the pool's price when it ran: the initial price, then each swap's.
    const ordered = [...mods.map((l) => ["mod", l]), ...swaps.map((l) => ["swap", l])]
      .sort((a, b) => a[1].blockNumber - b[1].blockNumber || (a[1].index ?? 0) - (b[1].index ?? 0));
    const priceNow = new Map([...pools.values()].map((pl) => [pl.id, pl.initSqrtP]));
    const events = [];
    for (const [kind, l] of ordered) {
      const pl = pools.get(l.args.id);
      if (!pl) continue;
      if (kind === "mod") {
        const k = `${l.args.tickLower}:${l.args.tickUpper}`;
        const tl = Number(l.args.tickLower), tu = Number(l.args.tickUpper);
        const r = pl.stats.ranges.get(k) || { tl, tu, L: 0n };
        r.L += l.args.liquidityDelta;
        pl.stats.ranges.set(k, r);
        const d = l.args.liquidityDelta;
        const add = d >= 0n;
        const [a0, a1] = V4.amountsForLiquidity(priceNow.get(pl.id), V4.sqrtPriceAtTick(tl), V4.sqrtPriceAtTick(tu), add ? d : -d, add);
        events.push({ kind: add ? "add" : "remove", pool: pl, block: l.blockNumber, tx: l.transactionHash, log: l, amount0: a0, amount1: a1 });
        continue;
      }
      const { amount0, amount1, fee } = l.args;
      priceNow.set(pl.id, l.args.sqrtPriceX96);
      const s = { block: l.blockNumber, tx: l.transactionHash, amount0, amount1, sqrtP: l.args.sqrtPriceX96, fee: Number(fee) };
      pl.stats.swaps.push(s);
      events.push({ kind: "swap", pool: pl, block: l.blockNumber, tx: l.transactionHash, swap: s, log: l });
      if (l.blockNumber >= since) {
        // amount0/amount1 are the swapper's deltas: the negative one was paid in.
        pl.stats.n24++;
        if (amount0 < 0n) { pl.stats.vol0 += -amount0; pl.stats.fees0 += (-amount0 * BigInt(fee)) / 1000000n; }
        if (amount1 < 0n) { pl.stats.vol1 += -amount1; pl.stats.fees1 += (-amount1 * BigInt(fee)) / 1000000n; }
        // One unit (the pool's quote token): the swap's quote-token leg; the
        // fee, paid in the input token, at the swap's own rate.
        const legs = [abs(amount0) / 10 ** pl.t0.decimals, abs(amount1) / 10 ** pl.t1.decimals];
        const qv = legs[pl.q], ov = legs[1 - pl.q];
        const f = Number(fee) / 1e6;
        const paidQuote = (pl.q === 0 ? amount0 : amount1) < 0n;
        pl.stats.volQ += qv;
        pl.stats.feesQ += paidQuote ? qv * f : (ov > 0 ? ov * f * (qv / ov) : 0);
      }
    }
    for (const pl of pools.values()) {
      let p0 = 0n, p1 = 0n;
      for (const r of pl.stats.ranges.values()) {
        if (r.L <= 0n) continue;
        const [a, b] = V4.amountsForLiquidity(pl.sqrtP, V4.sqrtPriceAtTick(r.tl), V4.sqrtPriceAtTick(r.tu), r.L);
        p0 += a; p1 += b;
      }
      pl.stats.pooled0 = p0;
      pl.stats.pooled1 = p1;
    }
    events.sort((a, b) => b.block - a.block || (b.log?.index ?? 0) - (a.log?.index ?? 0));
    return { events, since, now, head: head.number };
  }

  // ---------------------------------------------------------- routes and quotes

  /// Routes from a to b: every pool of the pair, then two-pool routes through any
  /// currency both share a pool with. Pools without liquidity are left out.
  routes(a, b) {
    a = getAddress(a); b = getAddress(b);
    const live = [...this.pools.values()].filter((pl) => pl.liquidity === null || pl.liquidity > 0n);
    const hop = (pl, from) => ({ key: pl.key, zeroForOne: pl.key.currency0 === from, pool: pl });
    const touches = (pl, c) => pl.key.currency0 === c || pl.key.currency1 === c;
    const other = (pl, c) => (pl.key.currency0 === c ? pl.key.currency1 : pl.key.currency0);
    const out = live.filter((pl) => touches(pl, a) && touches(pl, b)).map((pl) => ({ currencyIn: a, currencyOut: b, hops: [hop(pl, a)] }));
    for (const p1 of live.filter((pl) => touches(pl, a) && !touches(pl, b))) {
      const mid = other(p1, a);
      for (const p2 of live.filter((pl) => touches(pl, mid) && touches(pl, b) && !touches(pl, a))) {
        out.push({ currencyIn: a, currencyOut: b, hops: [hop(p1, a), hop(p2, mid)] });
      }
    }
    return out.slice(0, 16);
  }

  /// The V4Quoter's answer for one route: the amount out (exact input) or in (exact output).
  async quote(route, exactIn, amount) {
    const single = route.hops.length === 1;
    const h0 = route.hops[0];
    if (exactIn) {
      const r = single ? await this.quoter.quoteExactInputSingle.staticCall([V4.keyTupleOf(h0.key), h0.zeroForOne, amount, "0x"])
        : await this.quoter.quoteExactInput.staticCall([route.currencyIn, V4.pathExactIn(route), amount]);
      return r[0];
    }
    const r = single ? await this.quoter.quoteExactOutputSingle.staticCall([V4.keyTupleOf(h0.key), h0.zeroForOne, amount, "0x"])
      : await this.quoter.quoteExactOutput.staticCall([route.currencyOut, V4.pathExactOut(route), amount]);
    return r[0];
  }

  /// The best route by quote: { route, amountIn, amountOut } or { error } when none quotes.
  async best(a, b, exactIn, amount) {
    const routes = this.routes(a, b);
    if (!routes.length) return { error: "no-route" };
    const qs = await Promise.all(routes.map((r) => this.quote(r, exactIn, amount).then((q) => ({ r, q }), (e) => ({ r, e }))));
    const ok = qs.filter((x) => x.q !== undefined && x.q > 0n);
    if (!ok.length) return { error: "no-quote", cause: qs[0] && qs[0].e };
    ok.sort((x, y) => (exactIn ? (y.q > x.q ? 1 : y.q < x.q ? -1 : 0) : (x.q > y.q ? 1 : x.q < y.q ? -1 : 0)));
    const { r, q } = ok[0];
    return { route: r, amountIn: exactIn ? amount : q, amountOut: exactIn ? q : amount, considered: routes.length };
  }

  /// Price impact of a quote against the pools' current prices, LP fees excluded (a fraction).
  static impact(route, amountIn, amountOut) {
    let mid = 1, keep = 1;
    for (const hp of route.hops) {
      const r = Number(hp.pool.sqrtP) / 2 ** 96;
      mid *= hp.zeroForOne ? r * r : 1 / (r * r);
      keep *= 1 - (hp.pool.lpFee ?? hp.key.fee) / 1e6;
    }
    const ideal = Number(amountIn) * mid * keep;
    if (!(ideal > 0)) return null;
    return Math.max(0, 1 - Number(amountOut) / ideal);
  }

  // ---------------------------------------------------------- approvals

  /// The approvals `spender` needs to pull `amount` of `token` through Permit2:
  /// the token to Permit2 (unlimited, once per token) and Permit2 to the spender
  /// (amount, 30 days). [] for native STRK (sent as value) or when both cover it.
  async permit2Calls(token, spender, spenderName, amount, fmtAmt) {
    if (token.native || amount === 0n) return [];
    const me = account(this.env);
    const p2 = this.u.permit2.evm;
    const [erc, [amt, exp]] = await Promise.all([token.contract.allowance(me, p2), this.permit2.allowance(me, token.address, spender)]);
    const calls = [];
    const callOf = async (c, fn, args, label) => {
      const tx = await c.getFunction(fn).populateTransaction(...args);
      return { to: tx.to, data: tx.data, value: 0n, label };
    };
    if (erc < amount) calls.push(await callOf(token.contract, "approve", [p2, (1n << 256n) - 1n], `${token.label}.approve(Permit2, unlimited)`));
    const now = BigInt(Math.floor(Date.now() / 1000));
    if (!(amt >= amount && exp > now + 600n)) {
      calls.push(await callOf(this.permit2, "approve", [token.address, spender, amount > MAX160 ? MAX160 : amount, now + 30n * 86400n],
        `Permit2.approve(${token.label}, ${spenderName}, ${fmtAmt(amount, token)} ${token.label}, 30 days)`));
    }
    return calls;
  }

  // ---------------------------------------------------------- positions

  /// The account's positions (PositionManager NFTs it owns now): pool, range,
  /// liquidity, amounts at the current price and fees owed.
  async positions(owner) {
    if (!this.posm) return [];
    const logs = await this.posm.queryFilter(this.posm.filters.Transfer(null, owner), this.u.positionManager.deploy_block || 0, "latest");
    const ids = [...new Set(logs.map((l) => l.args.id))].sort((a, b) => (a < b ? 1 : -1));
    const out = await Promise.all(ids.map(async (id) => {
      const who = await this.posm.ownerOf(id).catch(() => null);
      if (!who || who.toLowerCase() !== owner.toLowerCase()) return null;
      return this.position(id);
    }));
    return out.filter(Boolean);
  }

  async position(id) {
    id = BigInt(id);
    const [[k, info], L, owner] = await Promise.all([this.posm.getPoolAndPositionInfo(id), this.posm.getPositionLiquidity(id), this.posm.ownerOf(id).catch(() => null)]);
    const key = { currency0: getAddress(k[0]), currency1: getAddress(k[1]), fee: Number(k[2]), tickSpacing: Number(k[3]), hooks: getAddress(k[4]) };
    if (key.currency0 === V4.ZERO && key.currency1 === V4.ZERO) return null; // never minted, or burned
    const pi = V4.positionInfo(info);
    const pid = V4.poolId(key);
    await this.loadPools();
    let pool = this.pools.get(pid);
    if (!pool) pool = { id: pid, key, t0: await this.currency(key.currency0), t1: await this.currency(key.currency1), sqrtP: null, tick: null, lpFee: key.fee, liquidity: null };
    const pos = { id, key, pool, tickLower: pi.tickLower, tickUpper: pi.tickUpper, liquidity: L, owner, fees0: null, fees1: null, amount0: null, amount1: null };
    if (pool.sqrtP !== null) {
      [pos.amount0, pos.amount1] = V4.amountsForLiquidity(pool.sqrtP, V4.sqrtPriceAtTick(pi.tickLower), V4.sqrtPriceAtTick(pi.tickUpper), L);
      pos.inRange = pool.tick >= pi.tickLower && pool.tick < pi.tickUpper;
    }
    if (this.sv) {
      try {
        const [p, g] = await Promise.all([
          this.sv.getPositionInfo(pid, this.u.positionManager.evm, pi.tickLower, pi.tickUpper, toBeHex(id, 32)),
          this.sv.getFeeGrowthInside(pid, pi.tickLower, pi.tickUpper),
        ]);
        pos.fees0 = V4.feesOwed(p[0], g[0], p[1]);
        pos.fees1 = V4.feesOwed(p[0], g[1], p[2]);
      } catch (e) { /* fees stay unknown */ }
    }
    return pos;
  }
}

export { short };
