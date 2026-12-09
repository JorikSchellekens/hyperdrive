// Uniswap v4 arithmetic and calldata, independent of the page: TickMath,
// LiquidityAmounts, pool ids, and the action encodings of the
// UniversalRouter (V4_SWAP) and PositionManager (modifyLiquidities).
// Constants and layouts from v4-core TickMath.sol, v4-periphery
// Actions.sol, CalldataDecoder.sol and PositionInfoLibrary.sol.

import { AbiCoder, keccak256, concat, toBeHex } from "ethers";

const coder = AbiCoder.defaultAbiCoder();
export const Q96 = 1n << 96n;
export const MIN_TICK = -887272;
export const MAX_TICK = 887272;
export const ZERO = "0x0000000000000000000000000000000000000000";

export const ACTIONS = {
  INCREASE_LIQUIDITY: 0x00, DECREASE_LIQUIDITY: 0x01, MINT_POSITION: 0x02, BURN_POSITION: 0x03,
  SWAP_EXACT_IN_SINGLE: 0x06, SWAP_EXACT_IN: 0x07, SWAP_EXACT_OUT_SINGLE: 0x08, SWAP_EXACT_OUT: 0x09,
  SETTLE_ALL: 0x0c, SETTLE_PAIR: 0x0d, TAKE_ALL: 0x0f, TAKE_PAIR: 0x11, CLOSE_CURRENCY: 0x12, SWEEP: 0x14,
};
// UniversalRouter Commands.sol; MSG_SENDER is ActionConstants.MSG_SENDER.
export const COMMANDS = { SWEEP: 0x04, V4_SWAP: 0x10 };
export const MSG_SENDER = "0x0000000000000000000000000000000000000001";
// The fee tiers the Uniswap interface offers, with their usual tick spacings.
export const FEE_TIERS = [
  { fee: 100, tickSpacing: 1 }, { fee: 500, tickSpacing: 10 }, { fee: 3000, tickSpacing: 60 }, { fee: 10000, tickSpacing: 200 },
];
// LPFeeLibrary.DYNAMIC_FEE_FLAG: the hook sets the fee.
export const DYNAMIC_FEE = 0x800000;

const KEY = "tuple(address currency0, address currency1, uint24 fee, int24 tickSpacing, address hooks)";
const keyTuple = (k) => [k.currency0, k.currency1, k.fee, k.tickSpacing, k.hooks];
export const keyTupleOf = keyTuple;

/// TickMath.getSqrtPriceAtTick.
export function sqrtPriceAtTick(tick) {
  const t = BigInt(tick);
  const abs = t < 0n ? -t : t;
  if (abs > BigInt(MAX_TICK)) throw new Error("tick out of range");
  let p = abs & 1n ? 0xfffcb933bd6fad37aa2d162d1a594001n : 1n << 128n;
  const M = [
    [0x2n, 0xfff97272373d413259a46990580e213an], [0x4n, 0xfff2e50f5f656932ef12357cf3c7fdccn], [0x8n, 0xffe5caca7e10e4e61c3624eaa0941cd0n],
    [0x10n, 0xffcb9843d60f6159c9db58835c926644n], [0x20n, 0xff973b41fa98c081472e6896dfb254c0n], [0x40n, 0xff2ea16466c96a3843ec78b326b52861n],
    [0x80n, 0xfe5dee046a99a2a811c461f1969c3053n], [0x100n, 0xfcbe86c7900a88aedcffc83b479aa3a4n], [0x200n, 0xf987a7253ac413176f2b074cf7815e54n],
    [0x400n, 0xf3392b0822b70005940c7a398e4b70f3n], [0x800n, 0xe7159475a2c29b7443b29c7fa6e889d9n], [0x1000n, 0xd097f3bdfd2022b8845ad8f792aa5825n],
    [0x2000n, 0xa9f746462d870fdf8a65dc1f90e061e5n], [0x4000n, 0x70d869a156d2a1b890bb3df62baf32f7n], [0x8000n, 0x31be135f97d08fd981231505542fcfa6n],
    [0x10000n, 0x9aa508b5b7a84e1c677de54f3e99bc9n], [0x20000n, 0x5d6af8dedb81196699c329225ee604n], [0x40000n, 0x2216e584f5fa1ea926041bedfe98n],
    [0x80000n, 0x48a170391f7dc42444e8fa2n],
  ];
  for (const [bit, m] of M) if (abs & bit) p = (p * m) >> 128n;
  if (t > 0n) p = ((1n << 256n) - 1n) / p;
  return (p >> 32n) + (p % (1n << 32n) === 0n ? 0n : 1n);
}

export const minUsableTick = (spacing) => Math.ceil(MIN_TICK / spacing) * spacing;
export const maxUsableTick = (spacing) => Math.floor(MAX_TICK / spacing) * spacing;

const mulDiv = (a, b, d) => (a * b) / d;
const mulDivUp = (a, b, d) => (a * b + d - 1n) / d;

/// LiquidityAmounts.getLiquidityForAmounts.
export function liquidityForAmounts(sqrtP, sqrtA, sqrtB, amount0, amount1) {
  if (sqrtA > sqrtB) [sqrtA, sqrtB] = [sqrtB, sqrtA];
  const l0 = (a, b) => mulDiv(amount0, mulDiv(a, b, Q96), b - a);
  const l1 = (a, b) => mulDiv(amount1, Q96, b - a);
  if (sqrtP <= sqrtA) return l0(sqrtA, sqrtB);
  if (sqrtP < sqrtB) {
    const x = l0(sqrtP, sqrtB), y = l1(sqrtA, sqrtP);
    return x < y ? x : y;
  }
  return l1(sqrtA, sqrtB);
}

/// Token amounts for liquidity in [sqrtA, sqrtB] at sqrtP (SqrtPriceMath, rounded up when `up`).
export function amountsForLiquidity(sqrtP, sqrtA, sqrtB, L, up = false) {
  if (sqrtA > sqrtB) [sqrtA, sqrtB] = [sqrtB, sqrtA];
  const a0 = (a, b) => (up ? mulDivUp(mulDivUp(L << 96n, b - a, b), 1n, a) : mulDiv(L << 96n, b - a, b) / a);
  const a1 = (a, b) => (up ? mulDivUp(L, b - a, Q96) : mulDiv(L, b - a, Q96));
  if (sqrtP <= sqrtA) return [a0(sqrtA, sqrtB), 0n];
  if (sqrtP < sqrtB) return [a0(sqrtP, sqrtB), a1(sqrtA, sqrtP)];
  return [0n, a1(sqrtA, sqrtB)];
}

/// Price of token0 in token1, in whole tokens.
export function price(sqrtP, dec0, dec1) {
  const r = Number(sqrtP) / 2 ** 96;
  return r * r * 10 ** (dec0 - dec1);
}

export function poolId(key) {
  return keccak256(coder.encode([KEY], [keyTuple(key)]));
}

/// PositionInfo: 200 bits poolId | 24 bits tickUpper | 24 bits tickLower | 8 bits hasSubscriber.
export function positionInfo(info) {
  const i = BigInt(info);
  const s24 = (v) => Number(BigInt.asIntN(24, v & 0xffffffn));
  return { tickLower: s24(i >> 8n), tickUpper: s24(i >> 32n), hasSubscriber: (i & 0xffn) !== 0n };
}

const actions = (list) => concat(list.map((a) => toBeHex(a, 1)));
const unlock = (acts, params) => coder.encode(["bytes", "bytes[]"], [actions(acts), params]);

/// UniversalRouter execute(commands, inputs, deadline) arguments of an exact-input single-pool swap.
export function swapExactInSingle(key, zeroForOne, amountIn, minOut) {
  const cin = zeroForOne ? key.currency0 : key.currency1;
  const cout = zeroForOne ? key.currency1 : key.currency0;
  const params = [
    coder.encode([`tuple(${KEY} poolKey, bool zeroForOne, uint128 amountIn, uint128 amountOutMinimum, bytes hookData)`], [[keyTuple(key), zeroForOne, amountIn, minOut, "0x"]]),
    coder.encode(["address", "uint256"], [cin, amountIn]),
    coder.encode(["address", "uint256"], [cout, minOut]),
  ];
  return { commands: toBeHex(COMMANDS.V4_SWAP, 1), inputs: [unlock([ACTIONS.SWAP_EXACT_IN_SINGLE, ACTIONS.SETTLE_ALL, ACTIONS.TAKE_ALL], params)] };
}

/// PositionManager modifyLiquidities unlockData: mint a position and pay
/// both currencies; with a native currency0, sweep the unused value back.
export function mintPosition(key, tickLower, tickUpper, L, amount0Max, amount1Max, owner) {
  const acts = [ACTIONS.MINT_POSITION, ACTIONS.SETTLE_PAIR];
  const params = [
    coder.encode([KEY, "int24", "int24", "uint256", "uint128", "uint128", "address", "bytes"], [keyTuple(key), tickLower, tickUpper, L, amount0Max, amount1Max, owner, "0x"]),
    coder.encode(["address", "address"], [key.currency0, key.currency1]),
  ];
  if (key.currency0 === ZERO) {
    acts.push(ACTIONS.SWEEP);
    params.push(coder.encode(["address", "address"], [ZERO, owner]));
  }
  return unlock(acts, params);
}

/// unlockData that removes liquidity (or burns the position) and takes both currencies.
export function removeLiquidity(key, tokenId, L, amount0Min, amount1Min, recipient, burn) {
  const first = burn
    ? [ACTIONS.BURN_POSITION, coder.encode(["uint256", "uint128", "uint128", "bytes"], [tokenId, amount0Min, amount1Min, "0x"])]
    : [ACTIONS.DECREASE_LIQUIDITY, coder.encode(["uint256", "uint256", "uint128", "uint128", "bytes"], [tokenId, L, amount0Min, amount1Min, "0x"])];
  return unlock([first[0], ACTIONS.TAKE_PAIR], [first[1], coder.encode(["address", "address", "address"], [key.currency0, key.currency1, recipient])]);
}

// ---------------------------------------------------------------- prices and ticks

/// TickMath.getTickAtSqrtPrice: the greatest tick whose sqrt price is <= sqrtP.
export function tickAtSqrtPrice(sqrtP) {
  sqrtP = BigInt(sqrtP);
  const r = Number(sqrtP) / 2 ** 96;
  let t = Math.floor(Math.log(r * r) / Math.log(1.0001));
  t = Math.max(MIN_TICK, Math.min(MAX_TICK, t));
  while (t > MIN_TICK && sqrtPriceAtTick(t) > sqrtP) t--;
  while (t < MAX_TICK && sqrtPriceAtTick(t + 1) <= sqrtP) t++;
  return t;
}

/// Price of token0 in token1 (whole tokens) at a tick.
export function priceAtTick(tick, dec0, dec1) {
  return 1.0001 ** tick * 10 ** (dec0 - dec1);
}

/// The tick nearest a price of token0 in token1 (whole tokens), not rounded to a spacing.
export function tickAtPrice(p, dec0, dec1) {
  if (!(p > 0)) throw new Error("enter a price above 0");
  const t = Math.round(Math.log(p * 10 ** (dec1 - dec0)) / Math.log(1.0001));
  return Math.max(MIN_TICK, Math.min(MAX_TICK, t));
}

/// The usable tick (a multiple of spacing, within the bounds) nearest `tick`.
export function nearestUsableTick(tick, spacing) {
  const t = Math.round(tick / spacing) * spacing;
  return Math.max(minUsableTick(spacing), Math.min(maxUsableTick(spacing), t));
}

export function isqrt(n) {
  if (n < 0n) throw new Error("negative");
  if (n < 2n) return n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (x * x > n) x = (x + n / x) >> 1n;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x;
}

export const MIN_SQRT_PRICE = 4295128739n;
export const MAX_SQRT_PRICE = 1461446703485210103287273052203988822378723970342n;

/// sqrtPriceX96 of a decimal price text of token0 in token1 (whole tokens), exact up to the integer sqrt.
export function sqrtPriceFromPrice(text, dec0, dec1) {
  const m = String(text).trim().replace(/[,_\s]/g, "").match(/^(\d*)(?:\.(\d*))?$/);
  if (!m || (!m[1] && !m[2])) throw new Error("enter a price like 1.5");
  const frac = m[2] || "";
  const num = BigInt((m[1] || "0") + frac) * 10n ** BigInt(dec1);
  const den = 10n ** BigInt(frac.length) * 10n ** BigInt(dec0);
  if (num === 0n) throw new Error("enter a price above 0");
  const s = isqrt((num << 192n) / den);
  if (s < MIN_SQRT_PRICE || s >= MAX_SQRT_PRICE) throw new Error("price out of the range Uniswap v4 supports");
  return s;
}

/// Liquidity from an amount of token0 alone (null when the range holds no token0 at this price).
export function liquidityForAmount0(sqrtP, sqrtA, sqrtB, amount0) {
  if (sqrtA > sqrtB) [sqrtA, sqrtB] = [sqrtB, sqrtA];
  if (sqrtP >= sqrtB) return null;
  const lo = sqrtP > sqrtA ? sqrtP : sqrtA;
  return mulDiv(amount0, mulDiv(lo, sqrtB, Q96), sqrtB - lo);
}

/// Liquidity from an amount of token1 alone (null when the range holds no token1 at this price).
export function liquidityForAmount1(sqrtP, sqrtA, sqrtB, amount1) {
  if (sqrtA > sqrtB) [sqrtA, sqrtB] = [sqrtB, sqrtA];
  if (sqrtP <= sqrtA) return null;
  const hi = sqrtP < sqrtB ? sqrtP : sqrtB;
  return mulDiv(amount1, Q96, hi - sqrtA);
}

/// Fees owed to a position: (feeGrowthInside now - at the last update) * liquidity / 2^128, wrapping as uint256.
export function feesOwed(L, insideNow, insideLast) {
  const d = BigInt.asUintN(256, BigInt(insideNow) - BigInt(insideLast));
  return (d * BigInt(L)) >> 128n;
}

// ---------------------------------------------------------------- swaps along a route

// A route: { currencyIn, currencyOut, hops: [{ key, zeroForOne }] } from currencyIn to currencyOut.

/// PathKeys for exact input: each hop's output currency (V4Router._swapExactInput).
export function pathExactIn(route) {
  return route.hops.map((hp) => [hp.zeroForOne ? hp.key.currency1 : hp.key.currency0, hp.key.fee, hp.key.tickSpacing, hp.key.hooks, "0x"]);
}

/// PathKeys for exact output: each hop's input currency, in path order (V4Router._swapExactOutput walks it backwards).
export function pathExactOut(route) {
  return route.hops.map((hp) => [hp.zeroForOne ? hp.key.currency0 : hp.key.currency1, hp.key.fee, hp.key.tickSpacing, hp.key.hooks, "0x"]);
}

const PATH = "tuple(address intermediateCurrency, uint24 fee, int24 tickSpacing, address hooks, bytes hookData)[]";

/// UniversalRouter execute(commands, inputs) of an exact-input swap along a route (one or more pools).
export function swapExactIn(route, amountIn, minOut) {
  const single = route.hops.length === 1;
  const first = single
    ? coder.encode([`tuple(${KEY} poolKey, bool zeroForOne, uint128 amountIn, uint128 amountOutMinimum, bytes hookData)`], [[keyTuple(route.hops[0].key), route.hops[0].zeroForOne, amountIn, minOut, "0x"]])
    : coder.encode([`tuple(address currencyIn, ${PATH} path, uint128 amountIn, uint128 amountOutMinimum)`], [[route.currencyIn, pathExactIn(route), amountIn, minOut]]);
  const params = [first, coder.encode(["address", "uint256"], [route.currencyIn, amountIn]), coder.encode(["address", "uint256"], [route.currencyOut, minOut])];
  return { commands: toBeHex(COMMANDS.V4_SWAP, 1), inputs: [unlock([single ? ACTIONS.SWAP_EXACT_IN_SINGLE : ACTIONS.SWAP_EXACT_IN, ACTIONS.SETTLE_ALL, ACTIONS.TAKE_ALL], params)] };
}

/// UniversalRouter execute(commands, inputs) of an exact-output swap. With native
/// input the router holds maxIn as msg.value; SWEEP returns what the swap did not use.
export function swapExactOut(route, amountOut, maxIn) {
  const single = route.hops.length === 1;
  const first = single
    ? coder.encode([`tuple(${KEY} poolKey, bool zeroForOne, uint128 amountOut, uint128 amountInMaximum, bytes hookData)`], [[keyTuple(route.hops[0].key), route.hops[0].zeroForOne, amountOut, maxIn, "0x"]])
    : coder.encode([`tuple(address currencyOut, ${PATH} path, uint128 amountOut, uint128 amountInMaximum)`], [[route.currencyOut, pathExactOut(route), amountOut, maxIn]]);
  const params = [first, coder.encode(["address", "uint256"], [route.currencyIn, maxIn]), coder.encode(["address", "uint256"], [route.currencyOut, amountOut])];
  const inputs = [unlock([single ? ACTIONS.SWAP_EXACT_OUT_SINGLE : ACTIONS.SWAP_EXACT_OUT, ACTIONS.SETTLE_ALL, ACTIONS.TAKE_ALL], params)];
  if (route.currencyIn !== ZERO) return { commands: toBeHex(COMMANDS.V4_SWAP, 1), inputs };
  inputs.push(coder.encode(["address", "address", "uint256"], [ZERO, MSG_SENDER, 0n]));
  return { commands: concat([toBeHex(COMMANDS.V4_SWAP, 1), toBeHex(COMMANDS.SWEEP, 1)]), inputs };
}

// ---------------------------------------------------------------- positions

/// unlockData that adds liquidity to a position. CLOSE_CURRENCY settles what
/// is owed or takes what is due (fees can exceed the amount added); with a
/// native currency0, SWEEP returns the unused value.
export function increaseLiquidity(key, tokenId, L, amount0Max, amount1Max, owner) {
  const acts = [ACTIONS.INCREASE_LIQUIDITY, ACTIONS.CLOSE_CURRENCY, ACTIONS.CLOSE_CURRENCY];
  const params = [
    coder.encode(["uint256", "uint256", "uint128", "uint128", "bytes"], [tokenId, L, amount0Max, amount1Max, "0x"]),
    coder.encode(["address"], [key.currency0]), coder.encode(["address"], [key.currency1]),
  ];
  if (key.currency0 === ZERO) {
    acts.push(ACTIONS.SWEEP);
    params.push(coder.encode(["address", "address"], [ZERO, owner]));
  }
  return unlock(acts, params);
}

/// unlockData that removes liquidity (0 collects the fees only) and takes both currencies to `recipient`.
export function decreaseLiquidity(key, tokenId, L, amount0Min, amount1Min, recipient) {
  return unlock([ACTIONS.DECREASE_LIQUIDITY, ACTIONS.TAKE_PAIR], [
    coder.encode(["uint256", "uint256", "uint128", "uint128", "bytes"], [tokenId, L, amount0Min, amount1Min, "0x"]),
    coder.encode(["address", "address", "address"], [key.currency0, key.currency1, recipient]),
  ]);
}

/// Sort two currencies into a pool's (currency0, currency1).
export function sortCurrencies(a, b) {
  return BigInt(a) < BigInt(b) ? [a, b] : [b, a];
}
