// Morpho Blue's share, interest and health arithmetic (SharesMathLib,
// MathLib, MorphoBalancesLib, Morpho._isHealthy), in BigInt, and the rates
// the app shows (borrow and supply APY, a MetaMorpho vault's APY).

export const WAD = 10n ** 18n;
export const ORACLE_PRICE_SCALE = 10n ** 36n;
const VIRTUAL_SHARES = 10n ** 6n;
const VIRTUAL_ASSETS = 1n;
const YEAR = 365 * 86400;

export const toAssetsDown = (shares, totalAssets, totalShares) => (BigInt(shares) * (BigInt(totalAssets) + VIRTUAL_ASSETS)) / (BigInt(totalShares) + VIRTUAL_SHARES);

export function toAssetsUp(shares, totalAssets, totalShares) {
  const d = BigInt(totalShares) + VIRTUAL_SHARES;
  return (BigInt(shares) * (BigInt(totalAssets) + VIRTUAL_ASSETS) + d - 1n) / d;
}

export const toSharesDown = (assets, totalAssets, totalShares) => (BigInt(assets) * (BigInt(totalShares) + VIRTUAL_SHARES)) / (BigInt(totalAssets) + VIRTUAL_ASSETS);

export function toSharesUp(assets, totalAssets, totalShares) {
  const d = BigInt(totalAssets) + VIRTUAL_ASSETS;
  return (BigInt(assets) * (BigInt(totalShares) + VIRTUAL_SHARES) + d - 1n) / d;
}

const wMulDown = (x, y) => (x * y) / WAD;
const mulDivUp = (x, y, d) => (x * y + d - 1n) / d;

/// MathLib.wTaylorCompounded: e^(x n) - 1, the first three terms.
export function wTaylorCompounded(x, n) {
  const first = BigInt(x) * BigInt(n);
  const second = (first * first) / (2n * WAD);
  const third = (second * first) / (3n * WAD);
  return first + second + third;
}

/// Market totals with interest accrued up to `now` (MorphoBalancesLib.expectedMarketBalances):
/// Morpho's stored totals are as of `lastUpdate`. `rate` is the IRM's
/// borrowRateView per second (WAD) or null (no IRM: no interest).
export function accrue(m, rate, now) {
  const out = { ...m };
  const elapsed = BigInt(now) - BigInt(m.lastUpdate);
  if (elapsed <= 0n || !rate || BigInt(m.totalBorrowAssets) === 0n) return out;
  const interest = wMulDown(BigInt(m.totalBorrowAssets), wTaylorCompounded(rate, elapsed));
  out.totalBorrowAssets = BigInt(m.totalBorrowAssets) + interest;
  out.totalSupplyAssets = BigInt(m.totalSupplyAssets) + interest;
  if (BigInt(m.fee) !== 0n) {
    const feeAmount = wMulDown(interest, BigInt(m.fee));
    const feeShares = toSharesDown(feeAmount, out.totalSupplyAssets - feeAmount, m.totalSupplyShares);
    out.totalSupplyShares = BigInt(m.totalSupplyShares) + feeShares;
  }
  out.lastUpdate = BigInt(now);
  return out;
}

/// Borrowed / supplied, 0..1 (0 for an empty market).
export function utilization(m) {
  const s = BigInt(m.totalSupplyAssets);
  return s === 0n ? 0 : Number((BigInt(m.totalBorrowAssets) * 1000000n) / s) / 1e6;
}

/// Assets that can leave the market now: supplied minus borrowed.
export const liquidity = (m) => {
  const l = BigInt(m.totalSupplyAssets) - BigInt(m.totalBorrowAssets);
  return l > 0n ? l : 0n;
};

/// Borrow APY from the IRM's per-second rate (WAD), compounded continuously as Morpho does (wTaylorCompounded).
export const borrowApy = (ratePerSecond) => Math.expm1((Number(ratePerSecond) / 1e18) * YEAR);

/// Supply APY: what borrowers pay, spread over suppliers, less the market fee
/// (Morpho docs: supplyAPY = borrowAPY x utilization x (1 - fee)).
export const supplyApy = (ratePerSecond, m) => borrowApy(ratePerSecond) * utilization(m) * (1 - Number(BigInt(m.fee)) / 1e18);

/// A MetaMorpho vault's APY: its markets' supply APYs weighted by the assets
/// the vault has in each, idle assets earning 0, less the vault's performance
/// fee. allocations: [{ assets: bigint, apy: number }]; fee in WAD. null
/// while the vault holds nothing.
export function vaultApy(allocations, fee) {
  let total = 0n, w = 0;
  for (const a of allocations) {
    total += BigInt(a.assets);
    w += Number(a.assets) * (a.apy || 0);
  }
  if (total === 0n) return null;
  return (w / Number(total)) * (1 - Number(BigInt(fee)) / 1e18);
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

/// The oracle price (ORACLE_PRICE_SCALE units) at which the position becomes
/// liquidatable: borrowed = collateral x price x LLTV. null without debt or collateral.
export function liquidationPrice(collateral, lltv, borrowed) {
  const c = BigInt(collateral), b = BigInt(borrowed);
  if (b === 0n || c === 0n) return null;
  return mulDivUp(b * ORACLE_PRICE_SCALE, WAD, c * BigInt(lltv));
}

/// The collateral that must stay for `borrowed` at `price` (rounded up), and
/// so the most that can be withdrawn.
export function maxWithdrawCollateral(collateral, price, lltv, borrowed) {
  const b = BigInt(borrowed), c = BigInt(collateral);
  if (b === 0n) return c;
  if (BigInt(price) === 0n || BigInt(lltv) === 0n) return 0n;
  const need = mulDivUp(mulDivUp(b, WAD, BigInt(lltv)), ORACLE_PRICE_SCALE, BigInt(price));
  return c > need ? c - need : 0n;
}

/// The most that can be borrowed now: the room under LLTV, capped by the market's liquidity.
export function maxBorrowable(collateral, price, lltv, borrowed, m) {
  const room = health(collateral, price, lltv, 0n).maxBorrow - BigInt(borrowed);
  const liq = liquidity(m);
  const v = room < liq ? room : liq;
  return v > 0n ? v : 0n;
}
