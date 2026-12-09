// Morpho app arithmetic: interest accrual (MorphoBalancesLib), rates,
// liquidation price and the limits the forms use.
import { test } from "node:test";
import assert from "node:assert/strict";
import {
  WAD, wTaylorCompounded, accrue, utilization, liquidity, supplyApy, borrowApy, vaultApy, liquidationPrice, maxWithdrawCollateral, maxBorrowable, health, toSharesDown, toAssetsDown,
} from "../src/apps/morpho-math.js";

const E18 = 10n ** 18n, SH = 10n ** 6n;
const m = { totalSupplyAssets: 1000n * E18, totalSupplyShares: 1000n * E18 * SH, totalBorrowAssets: 500n * E18, totalBorrowShares: 500n * E18 * SH, lastUpdate: 1000n, fee: 0n };
const RATE = 1585489599n; // 5% APR per second

test("wTaylorCompounded is e^x - 1 to three terms", () => {
  assert.equal(wTaylorCompounded(0n, 100n), 0n);
  const y = Number(wTaylorCompounded(RATE, 365n * 86400n)) / 1e18;
  assert.ok(Math.abs(y - Math.expm1(0.05)) < 1e-4, String(y));
});

test("accrue adds borrow interest to both totals, fee shares to supply shares", () => {
  assert.deepEqual(accrue(m, RATE, 1000n), m);
  assert.deepEqual(accrue(m, null, 5000n), m);
  const a = accrue(m, RATE, 1000n + 86400n);
  const interest = a.totalBorrowAssets - m.totalBorrowAssets;
  assert.ok(interest > 0n);
  assert.equal(a.totalSupplyAssets - m.totalSupplyAssets, interest);
  assert.equal(a.totalSupplyShares, m.totalSupplyShares);
  const f = accrue({ ...m, fee: E18 / 10n }, RATE, 1000n + 86400n);
  const feeAmount = (interest * (E18 / 10n)) / WAD;
  assert.equal(f.totalSupplyShares - m.totalSupplyShares, toSharesDown(feeAmount, f.totalSupplyAssets - feeAmount, m.totalSupplyShares));
  // The fee recipient's shares are worth the fee.
  assert.ok(feeAmount - toAssetsDown(f.totalSupplyShares - m.totalSupplyShares, f.totalSupplyAssets, f.totalSupplyShares) <= 1n);
});

test("utilization, liquidity, supply APY, vault APY", () => {
  assert.equal(utilization(m), 0.5);
  assert.equal(utilization({ ...m, totalSupplyAssets: 0n, totalBorrowAssets: 0n }), 0);
  assert.equal(liquidity(m), 500n * E18);
  assert.ok(Math.abs(supplyApy(RATE, m) - borrowApy(RATE) * 0.5) < 1e-12);
  assert.ok(Math.abs(supplyApy(RATE, { ...m, fee: E18 / 4n }) - borrowApy(RATE) * 0.5 * 0.75) < 1e-12);
  assert.equal(vaultApy([], 0n), null);
  assert.equal(vaultApy([{ assets: 0n, apy: 0.1 }], 0n), null);
  assert.ok(Math.abs(vaultApy([{ assets: 3n * E18, apy: 0.04 }, { assets: E18, apy: 0 }], E18 / 10n) - 0.03 * 0.9) < 1e-12);
});

test("liquidation price, max withdraw collateral, max borrow", () => {
  const price = 5n * 10n ** 35n; // 1 collateral = 0.5 loan (same decimals)
  const lltv = 77n * 10n ** 16n;
  const lp = liquidationPrice(4000n * E18, lltv, 1000n * E18);
  assert.ok(Math.abs(Number(lp) / 1e36 - 1000 / (4000 * 0.77)) < 1e-12);
  // The liquidation price is the boundary:
  assert.equal(health(4000n * E18, lp + 10n ** 18n, lltv, 1000n * E18).healthy, true); // just above: healthy (the check rounds down)
  assert.equal(health(4000n * E18, lp - 10n ** 18n, lltv, 1000n * E18).healthy, false);
  assert.equal(liquidationPrice(0n, lltv, 1n), null);
  assert.equal(liquidationPrice(1n, lltv, 0n), null);
  const w = maxWithdrawCollateral(4000n * E18, price, lltv, 1000n * E18);
  assert.equal(health(4000n * E18 - w, price, lltv, 1000n * E18).healthy, true);
  assert.equal(health(4000n * E18 - w - 10n ** 12n, price, lltv, 1000n * E18).healthy, false);
  assert.equal(maxWithdrawCollateral(7n, price, lltv, 0n), 7n);
  assert.equal(maxBorrowable(4000n * E18, price, lltv, 1000n * E18, m), 500n * E18); // room 540, liquidity 500
  assert.equal(maxBorrowable(4000n * E18, price, lltv, 1000n * E18, { ...m, totalBorrowAssets: 0n }), 540n * E18);
  assert.equal(maxBorrowable(0n, price, lltv, 1000n * E18, m), 0n);
});
