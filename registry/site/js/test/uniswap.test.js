// Uniswap v4 app math and calldata added for the swap, explore and positions
// views: ticks from prices, sqrt prices from decimal text, one-sided
// liquidity, fees owed, multi-hop routes and the position actions.

import test from "node:test";
import assert from "node:assert/strict";
import { AbiCoder, getBytes } from "ethers";
import * as V4 from "../src/apps/v4.js";

const coder = AbiCoder.defaultAbiCoder();
const A = "0x0000000000000000000000000000000000001001";
const B = "0x0000000000000000000000000000000000001002";
const C = "0x0000000000000000000000000000000000001003";
const ZERO = V4.ZERO;
const key = (c0, c1, fee = 3000, ts = 60) => ({ currency0: c0, currency1: c1, fee, tickSpacing: ts, hooks: ZERO });
const acts = (unlockData) => [...getBytes(coder.decode(["bytes", "bytes[]"], unlockData)[0])];

test("tickAtSqrtPrice inverts sqrtPriceAtTick", () => {
  for (const t of [V4.MIN_TICK, -887000, -60000, -1, 0, 1, 59, 60, 12345, 887000, V4.MAX_TICK - 1]) {
    assert.equal(V4.tickAtSqrtPrice(V4.sqrtPriceAtTick(t)), t);
    if (t < V4.MAX_TICK - 1) assert.equal(V4.tickAtSqrtPrice(V4.sqrtPriceAtTick(t + 1) - 1n), t);
  }
});

test("prices and ticks: tickAtPrice, priceAtTick, nearestUsableTick", () => {
  assert.equal(V4.tickAtPrice(1, 18, 18), 0);
  assert.equal(V4.tickAtPrice(1.0001 ** 600, 18, 18), 600);
  // 18 and 6 decimals: 2000 USDC per token0 is tick log(2000e-12)/log(1.0001).
  const t = V4.tickAtPrice(2000, 18, 6);
  assert.ok(Math.abs(V4.priceAtTick(t, 18, 6) - 2000) / 2000 < 1e-4);
  assert.equal(V4.nearestUsableTick(91, 60), 120);
  assert.equal(V4.nearestUsableTick(-89, 60), -60);
  assert.equal(V4.nearestUsableTick(V4.MAX_TICK, 60), V4.maxUsableTick(60));
  assert.throws(() => V4.tickAtPrice(0, 18, 18));
});

test("sqrtPriceFromPrice: exact integer square roots", () => {
  assert.equal(V4.sqrtPriceFromPrice("1", 18, 18), 1n << 96n);
  assert.equal(V4.sqrtPriceFromPrice("4", 18, 18), 2n << 96n);
  assert.equal(V4.sqrtPriceFromPrice("0.25", 18, 18), 1n << 95n);
  // 1 token0 (18 dec) = 1 token1 (6 dec): raw price 1e-12, sqrt 1e-6.
  assert.equal(V4.sqrtPriceFromPrice("1", 18, 6), V4.isqrt((1n << 192n) / 10n ** 12n));
  assert.throws(() => V4.sqrtPriceFromPrice("abc", 18, 18));
  assert.throws(() => V4.sqrtPriceFromPrice("0", 18, 18));
  for (const n of [0n, 1n, 2n, 3n, 4n, 99n, 100n, 10n ** 40n + 7n]) {
    const r = V4.isqrt(n);
    assert.ok(r * r <= n && (r + 1n) * (r + 1n) > n);
  }
});

test("one-sided liquidity agrees with liquidityForAmounts", () => {
  const sqrtP = V4.sqrtPriceAtTick(0), sa = V4.sqrtPriceAtTick(-600), sb = V4.sqrtPriceAtTick(600);
  const L0 = V4.liquidityForAmount0(sqrtP, sa, sb, 10n ** 18n);
  const [, need1] = V4.amountsForLiquidity(sqrtP, sa, sb, L0, true);
  const L = V4.liquidityForAmounts(sqrtP, sa, sb, 10n ** 18n, need1);
  assert.ok(L <= L0 && L0 - L <= L0 / 10n ** 12n);
  const L1 = V4.liquidityForAmount1(sqrtP, sa, sb, need1);
  assert.ok(L1 >= L0 - L0 / 10n ** 12n);
  // Out of range: below the range only token0, above only token1.
  assert.equal(V4.liquidityForAmount1(V4.sqrtPriceAtTick(-1200), sa, sb, 1n), null);
  assert.equal(V4.liquidityForAmount0(V4.sqrtPriceAtTick(1200), sa, sb, 1n), null);
});

test("feesOwed wraps feeGrowth as uint256", () => {
  const Q128 = 1n << 128n;
  assert.equal(V4.feesOwed(10n ** 18n, 3n * Q128, Q128), 2n * 10n ** 18n);
  assert.equal(V4.feesOwed(5n, 1n * Q128, (1n << 256n) - Q128), 10n);
  assert.equal(V4.feesOwed(0n, 5n * Q128, 0n), 0n);
});

const twoHop = { currencyIn: A, currencyOut: C, hops: [{ key: key(A, B), zeroForOne: true }, { key: key(B, C, 500, 10), zeroForOne: true }] };

test("swapExactIn: one hop is SWAP_EXACT_IN_SINGLE, two hops SWAP_EXACT_IN with each hop's output currency", () => {
  const one = V4.swapExactIn({ currencyIn: B, currencyOut: A, hops: [{ key: key(A, B), zeroForOne: false }] }, 5n, 4n);
  assert.equal(one.commands, "0x10");
  assert.deepEqual(acts(one.inputs[0]), [0x06, 0x0c, 0x0f]);
  const two = V4.swapExactIn(twoHop, 7n, 3n);
  assert.deepEqual(acts(two.inputs[0]), [0x07, 0x0c, 0x0f]);
  const [, params] = coder.decode(["bytes", "bytes[]"], two.inputs[0]);
  const [p] = coder.decode(["tuple(address,tuple(address,uint24,int24,address,bytes)[],uint128,uint128)"], params[0]);
  assert.equal(p[0], A);
  assert.deepEqual(p[1].map((k) => [k[0], Number(k[1]), Number(k[2])]), [[B, 3000, 60], [C, 500, 10]]);
  assert.equal(p[2], 7n);
  assert.equal(p[3], 3n);
  assert.deepEqual(coder.decode(["address", "uint256"], params[1]).toArray(), [A, 7n]);
  assert.deepEqual(coder.decode(["address", "uint256"], params[2]).toArray(), [C, 3n]);
});

test("swapExactOut: path of input currencies; native input adds SWEEP to the sender", () => {
  const two = V4.swapExactOut(twoHop, 9n, 11n);
  assert.equal(two.commands, "0x10");
  assert.deepEqual(acts(two.inputs[0]), [0x09, 0x0c, 0x0f]);
  const [, params] = coder.decode(["bytes", "bytes[]"], two.inputs[0]);
  const [p] = coder.decode(["tuple(address,tuple(address,uint24,int24,address,bytes)[],uint128,uint128)"], params[0]);
  assert.equal(p[0], C);
  assert.deepEqual(p[1].map((k) => k[0]), [A, B]);
  assert.deepEqual(coder.decode(["address", "uint256"], params[1]).toArray(), [A, 11n]);
  const nat = V4.swapExactOut({ currencyIn: ZERO, currencyOut: A, hops: [{ key: key(ZERO, A), zeroForOne: true }] }, 2n, 3n);
  assert.equal(nat.commands, "0x1004");
  assert.deepEqual(acts(nat.inputs[0]), [0x08, 0x0c, 0x0f]);
  assert.deepEqual(coder.decode(["address", "address", "uint256"], nat.inputs[1]).toArray(), [ZERO, V4.MSG_SENDER, 0n]);
});

test("increaseLiquidity closes both currencies; decreaseLiquidity takes the pair", () => {
  const owner = "0x00000000000000000000000000000000000000AA";
  assert.deepEqual(acts(V4.increaseLiquidity(key(A, B), 7n, 100n, 1n, 2n, owner)), [0x00, 0x12, 0x12]);
  assert.deepEqual(acts(V4.increaseLiquidity(key(ZERO, B), 7n, 100n, 1n, 2n, owner)), [0x00, 0x12, 0x12, 0x14]);
  const d = V4.decreaseLiquidity(key(A, B), 7n, 0n, 0n, 0n, owner);
  assert.deepEqual(acts(d), [0x01, 0x11]);
  const [, params] = coder.decode(["bytes", "bytes[]"], d);
  assert.deepEqual(coder.decode(["uint256", "uint256", "uint128", "uint128", "bytes"], params[0]).toArray(), [7n, 0n, 0n, 0n, "0x"]);
  assert.deepEqual(coder.decode(["address", "address", "address"], params[1]).toArray(), [A, B, owner]);
  assert.deepEqual(V4.sortCurrencies(B, A), [A, B]);
  assert.deepEqual(V4.sortCurrencies(ZERO, A), [ZERO, A]);
});
