// Morpho Blue's share and health arithmetic (SharesMathLib, MathLib,
// Morpho._isHealthy), in BigInt.

export const WAD = 10n ** 18n;
export const ORACLE_PRICE_SCALE = 10n ** 36n;
const VIRTUAL_SHARES = 10n ** 6n;
const VIRTUAL_ASSETS = 1n;

export const toAssetsDown = (shares, totalAssets, totalShares) => (BigInt(shares) * (BigInt(totalAssets) + VIRTUAL_ASSETS)) / (BigInt(totalShares) + VIRTUAL_SHARES);

export function toAssetsUp(shares, totalAssets, totalShares) {
  const d = BigInt(totalShares) + VIRTUAL_SHARES;
  return (BigInt(shares) * (BigInt(totalAssets) + VIRTUAL_ASSETS) + d - 1n) / d;
}

/// Health of a position: { collValue, maxBorrow, factor, ltv }. `factor` is
/// maxBorrow / borrowed (null without debt); the position is healthy while
/// maxBorrow >= borrowed (Morpho._isHealthy), i.e. factor >= 1.
export function health(collateral, price, lltv, borrowed) {
  const collValue = (BigInt(collateral) * BigInt(price)) / ORACLE_PRICE_SCALE;
  const maxBorrow = (collValue * BigInt(lltv)) / WAD;
  const b = BigInt(borrowed);
  return {
    collValue,
    maxBorrow,
    healthy: maxBorrow >= b,
    factor: b === 0n ? null : Number((maxBorrow * 1000000n) / b) / 1e6,
    ltv: collValue === 0n ? (b === 0n ? null : Infinity) : Number((b * 1000000n) / collValue) / 1e6,
  };
}

/// Borrow APY from the IRM's per-second rate (WAD), compounded continuously as Morpho does (wTaylorCompounded).
export const borrowApy = (ratePerSecond) => Math.expm1((Number(ratePerSecond) / 1e18) * 365 * 86400);
