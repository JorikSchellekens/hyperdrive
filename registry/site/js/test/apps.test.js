// The apps' arithmetic and calldata: Uniswap v4 TickMath, LiquidityAmounts
// and action encodings, Morpho Blue shares and health.
import { test } from "node:test";
import assert from "node:assert/strict";
import { AbiCoder, keccak256, getBytes } from "ethers";
import * as V4 from "../src/apps/v4.js";
import { toAssetsDown, toAssetsUp, health, borrowApy } from "../src/apps/morpho-math.js";
import { fmt, parseAmount } from "../src/apps/common.js";

const coder = AbiCoder.defaultAbiCoder();
const KEY = { currency0: "0x0000000000000000000000000000000000000000", currency1: "0x8f7504A261E55f7f125c5BDd70109c0738A7C0D8", fee: 3000, tickSpacing: 60, hooks: "0x0000000000000000000000000000000000000000" };

test("TickMath.getSqrtPriceAtTick: the v4-core constants", () => {
  assert.equal(V4.sqrtPriceAtTick(0), 1n << 96n);
  assert.equal(V4.sqrtPriceAtTick(V4.MIN_TICK), 4295128739n);
  assert.equal(V4.sqrtPriceAtTick(V4.MAX_TICK), 1461446703485210103287273052203988822378723970342n);
  // tick 1: sqrt(1.0001) * 2^96, within rounding.
  const one = V4.sqrtPriceAtTick(1);
  assert.ok(Math.abs(Number(one) / 2 ** 96 - Math.sqrt(1.0001)) < 1e-12);
  assert.ok(V4.sqrtPriceAtTick(-60) < V4.sqrtPriceAtTick(60));
  assert.equal(V4.minUsableTick(60), -887220);
  assert.equal(V4.maxUsableTick(60), 887220);
});

test("liquidity for amounts and back never needs more than was given", () => {
  const sqrtP = V4.sqrtPriceAtTick(100);
  for (const [tl, tu] of [[-600, 600], [120, 600], [-600, 60], [V4.minUsableTick(60), V4.maxUsableTick(60)]]) {
    const sa = V4.sqrtPriceAtTick(tl), sb = V4.sqrtPriceAtTick(tu);
    const a0 = 10n ** 18n, a1 = 3n * 10n ** 18n;
    const L = V4.liquidityForAmounts(sqrtP, sa, sb, a0, a1);
    assert.ok(L > 0n);
    const [u0, u1] = V4.amountsForLiquidity(sqrtP, sa, sb, L, true);
    assert.ok(u0 <= a0 + 1n && u1 <= a1 + 1n, `[${tl}, ${tu}]: ${u0} ${u1}`);
    const [d0, d1] = V4.amountsForLiquidity(sqrtP, sa, sb, L, false);
    assert.ok(d0 <= u0 && d1 <= u1);
  }
  assert.ok(Math.abs(V4.price(1n << 96n, 18, 6) - 1e12) < 1);
});

test("pool id, position info and the router / PositionManager encodings", () => {
  const id = V4.poolId(KEY);
  assert.equal(id, keccak256(coder.encode(["address", "address", "uint24", "int24", "address"], [KEY.currency0, KEY.currency1, KEY.fee, KEY.tickSpacing, KEY.hooks])));

  const info = (BigInt(id) & ~((1n << 56n) - 1n)) | (BigInt.asUintN(24, 600n) << 32n) | (BigInt.asUintN(24, -600n) << 8n) | 1n;
  assert.deepEqual(V4.positionInfo(info), { tickLower: -600, tickUpper: 600, hasSubscriber: true });

  const { commands, inputs } = V4.swapExactInSingle(KEY, true, 5n, 4n);
  assert.equal(commands, "0x10");
  const [acts, params] = coder.decode(["bytes", "bytes[]"], inputs[0]);
  assert.deepEqual([...getBytes(acts)], [0x06, 0x0c, 0x0f]);
  const [p0] = coder.decode(["tuple(tuple(address,address,uint24,int24,address),bool,uint128,uint128,bytes)"], params[0]);
  assert.equal(p0[0][1], KEY.currency1);
  assert.equal(p0[1], true);
  assert.equal(p0[2], 5n);
  assert.equal(p0[3], 4n);
  assert.deepEqual([...coder.decode(["address", "uint256"], params[1])], [KEY.currency0, 5n]);
  assert.deepEqual([...coder.decode(["address", "uint256"], params[2])], [KEY.currency1, 4n]);

  const owner = "0x0dBAaf49179b675DC6FB1A23AA13AE32f526e736";
  const mint = V4.mintPosition(KEY, -600, 600, 1000n, 7n, 8n, owner);
  const [ma, mp] = coder.decode(["bytes", "bytes[]"], mint);
  // currency0 is native: MINT_POSITION, SETTLE_PAIR, SWEEP.
  assert.deepEqual([...getBytes(ma)], [0x02, 0x0d, 0x14]);
  const m = coder.decode(["tuple(address,address,uint24,int24,address)", "int24", "int24", "uint256", "uint128", "uint128", "address", "bytes"], mp[0]);
  assert.deepEqual([m[1], m[2], m[3], m[4], m[5], m[6]], [-600n, 600n, 1000n, 7n, 8n, owner]);
  assert.deepEqual([...coder.decode(["address", "address"], mp[2])], [KEY.currency0, owner]);

  const burn = coder.decode(["bytes", "bytes[]"], V4.removeLiquidity(KEY, 9n, 1000n, 0n, 0n, owner, true));
  assert.deepEqual([...getBytes(burn[0])], [0x03, 0x11]);
  const dec = coder.decode(["bytes", "bytes[]"], V4.removeLiquidity(KEY, 9n, 500n, 1n, 2n, owner, false));
  assert.deepEqual([...getBytes(dec[0])], [0x01, 0x11]);
  assert.deepEqual([...coder.decode(["uint256", "uint256", "uint128", "uint128", "bytes"], dec[1][0])].slice(0, 4), [9n, 500n, 1n, 2n]);
  assert.deepEqual([...coder.decode(["address", "address", "address"], dec[1][1])], [KEY.currency0, KEY.currency1, owner]);
});

test("Morpho shares and health", () => {
  // Empty market: 1 asset buys 1e6 shares (virtual shares).
  assert.equal(toAssetsDown(10n ** 6n, 0n, 0n), 1n);
  assert.equal(toAssetsUp(1n, 100n, 10n ** 8n), 1n);
  assert.equal(toAssetsDown(1n, 100n, 10n ** 8n), 0n);
  // 1 collateral token (18 dec) at price 2000 (loan 6 dec): price = 2000e6 * 1e36 / 1e18.
  const price = 2000n * 10n ** 6n * 10n ** 36n / 10n ** 18n;
  const h = health(10n ** 18n, price, 86n * 10n ** 16n, 1000n * 10n ** 6n);
  assert.equal(h.maxBorrow, 1720n * 10n ** 6n);
  assert.equal(h.factor, 1.72);
  assert.equal(h.ltv, 0.5);
  assert.equal(h.healthy, true);
  assert.equal(health(10n ** 18n, price, 86n * 10n ** 16n, 0n).factor, null);
  assert.equal(health(0n, price, 86n * 10n ** 16n, 1n).healthy, false);
  assert.ok(Math.abs(borrowApy(1585489599n) - 0.0513) < 0.001); // 5% APR per second, compounded
});

test("amount text both ways", () => {
  assert.equal(parseAmount("1.5", 18), 15n * 10n ** 17n);
  assert.equal(parseAmount("1,000", 6), 10n ** 9n);
  assert.throws(() => parseAmount("1.1234567", 6), /at most 6 decimals/);
  assert.throws(() => parseAmount("abc", 6));
  assert.equal(fmt(1234567n * 10n ** 15n, 18), "1,234.567");
  assert.equal(fmt(1n, 18), "<0.000001");
  assert.equal(fmt(0n, 18), "0");
});
