// Morpho app data: Morpho Blue markets (CreateMarket logs, market state with
// interest accrued to the latest block, the oracle price, the IRM rate) and
// MetaMorpho vaults (queues, caps, allocations, APY), read through ethers
// over the EIP-1193 provider. Every number the app shows comes from here.

import { Contract, AbiCoder, keccak256, ZeroAddress } from "ethers";
import { ethersOf, fmt, short } from "./common.js";
import { batchOf, tokenInfoB } from "./morpho-batch.js";
import { toAssetsDown, toAssetsUp, accrue, utilization, liquidity, borrowApy, supplyApy, vaultApy } from "./morpho-math.js";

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
export const META_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function asset() view returns (address)",
  "function totalAssets() view returns (uint256)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function convertToAssets(uint256 shares) view returns (uint256)",
  "function maxDeposit(address) view returns (uint256)",
  "function maxWithdraw(address owner) view returns (uint256)",
  "function previewDeposit(uint256 assets) view returns (uint256)",
  "function previewWithdraw(uint256 assets) view returns (uint256)",
  "function fee() view returns (uint96)",
  "function curator() view returns (address)",
  "function owner() view returns (address)",
  "function guardian() view returns (address)",
  "function timelock() view returns (uint256)",
  "function supplyQueueLength() view returns (uint256)",
  "function supplyQueue(uint256) view returns (bytes32)",
  "function withdrawQueueLength() view returns (uint256)",
  "function withdrawQueue(uint256) view returns (bytes32)",
  "function config(bytes32) view returns (uint184 cap, bool enabled, uint64 removableAt)",
  "function pendingCap(bytes32) view returns (uint192 value, uint64 validAt)",
  "function deposit(uint256 assets, address receiver) returns (uint256)",
  "function withdraw(uint256 assets, address receiver, address owner) returns (uint256)",
  "function redeem(uint256 shares, address receiver, address owner) returns (uint256)",
  "event SubmitCap(address indexed caller, bytes32 indexed id, uint256 cap)",
  "error AllCapsReached()",
  "error NotEnoughLiquidity()",
  "error ZeroShares()",
  "error ERC4626ExceededMaxDeposit(address receiver, uint256 assets, uint256 max)",
  "error ERC4626ExceededMaxWithdraw(address owner, uint256 assets, uint256 max)",
  "error ERC4626ExceededMaxRedeem(address owner, uint256 shares, uint256 max)",
  "error ERC20InsufficientBalance(address sender, uint256 balance, uint256 needed)",
  "error ERC20InsufficientAllowance(address spender, uint256 allowance, uint256 needed)",
];
const ORACLE_ABI = ["function price() view returns (uint256)"];
const IRM_ABI = [`function borrowRateView(${MP} marketParams, (uint128,uint128,uint128,uint128,uint128,uint128) market) view returns (uint256)`];

export function marketId(params) {
  return keccak256(AbiCoder.defaultAbiCoder().encode(["address", "address", "address", "address", "uint256"], [params.loanToken, params.collateralToken, params.oracle, params.irm, params.lltv]));
}

// ---------------------------------------------------------------- display

export const pct = (x, dp = 2) => (x === null || x === undefined || !Number.isFinite(x) ? "-" : `${(x * 100).toFixed(dp)}%`);
export const amt = (v, tok, dp = 2) => `${fmt(v, tok.decimals, dp)} ${tok.symbol}`;
export const lltvPct = (lltv) => `${fmt(BigInt(lltv) * 100n, 18, 2)}%`;
export const marketName = (mk) => (mk.idle ? `Idle ${mk.loan.symbol}` : `${mk.coll.symbol} / ${mk.loan.symbol}`);
/// Oracle price as decimal text: loan token per collateral token.
export const priceText = (mk, raw, dp = 6) => fmt(raw, 36 + mk.loan.decimals - mk.coll.decimals, dp);

// ---------------------------------------------------------------- store

export class Store {
  constructor(env) {
    this.env = env;
    this.p = ethersOf(env);
    // Contract reads go through the Multicall3 batch runner (morpho-batch.js):
    // the reads of one step of a view are one eth_call.
    this.r = batchOf(env);
    this.cfg = env.cfg.contract;
    this.morpho = new Contract(this.cfg.evm, MORPHO_ABI, this.r);
    this.markets = new Map(); // id -> Promise<market>
    this.vaults = new Map(); // address (lower) -> Promise<vault>
    this.now = null;
    this.ids = null;
  }

  /// The latest block's timestamp: interest accrues to it.
  async clock(fresh) {
    if (this.now !== null && !fresh) return this.now;
    try {
      const b = await this.p.getBlock("latest");
      this.now = BigInt(b.timestamp);
    } catch (e) {
      this.now = BigInt(Math.floor(Date.now() / 1000));
    }
    return this.now;
  }

  /// Market ids from CreateMarket logs (cached).
  marketIds(fresh) {
    if (!this.ids || fresh) {
      this.ids = this.morpho.queryFilter(this.morpho.filters.CreateMarket(), this.cfg.deploy_block || 0, "latest")
        .then((logs) => [...new Set(logs.map((l) => l.args.id.toLowerCase()))]);
      this.ids.catch(() => { this.ids = null; });
    }
    return this.ids;
  }

  market(id, fresh) {
    id = id.toLowerCase();
    if (!this.markets.has(id) || fresh) {
      const pr = this.loadMarket(id);
      this.markets.set(id, pr);
      pr.catch(() => this.markets.delete(id));
    }
    return this.markets.get(id);
  }

  async loadMarket(id) {
    // Step 1: parameters and state together (the state does not need the parameters).
    const [params, r] = await Promise.all([this.morpho.idToMarketParams(id), this.morpho.market(id)]);
    if (params.loanToken === ZeroAddress) throw new Error(`no market ${short(id)} on this Morpho`);
    const mp = { loanToken: params.loanToken, collateralToken: params.collateralToken, oracle: params.oracle, irm: params.irm, lltv: params.lltv };
    const idle = mp.collateralToken === ZeroAddress;
    // Step 2: tokens, oracle price and IRM rate in one batch.
    const [loan, coll, now, price, rate] = await Promise.all([
      tokenInfoB(this.env, mp.loanToken), idle ? null : tokenInfoB(this.env, mp.collateralToken), this.clock(),
      // An oracle without code or reverting (stale feed): no price.
      mp.oracle === ZeroAddress ? null : new Contract(mp.oracle, ORACLE_ABI, this.r).price().catch(() => null),
      // An IRM that cannot be reached: no rate.
      mp.irm === ZeroAddress ? null : new Contract(mp.irm, IRM_ABI, this.r).borrowRateView([mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv], [r[0], r[1], r[2], r[3], r[4], r[5]]).catch(() => null),
    ]);
    const raw = { totalSupplyAssets: r[0], totalSupplyShares: r[1], totalBorrowAssets: r[2], totalBorrowShares: r[3], lastUpdate: r[4], fee: r[5] };
    const m = accrue(raw, rate, now);
    return {
      id, mp, idle, loan, coll, price, rate, raw, m,
      tuple: [mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv],
      util: utilization(m),
      liquidity: liquidity(m),
      borrowApy: rate === null ? (mp.irm === ZeroAddress ? 0 : null) : borrowApy(rate),
      supplyApy: rate === null ? (mp.irm === ZeroAddress ? 0 : null) : supplyApy(rate, m),
    };
  }

  /// A user's position in a market, in assets (interest accrued).
  async position(mk, user) {
    const r = await this.morpho.position(mk.id, user);
    return {
      supplyShares: r[0], borrowShares: r[1], collateral: r[2],
      supplied: toAssetsDown(r[0], mk.m.totalSupplyAssets, mk.m.totalSupplyShares),
      borrowed: toAssetsUp(r[1], mk.m.totalBorrowAssets, mk.m.totalBorrowShares),
    };
  }

  /// Every market from the logs, loaded; unreadable ones are left out.
  async allMarkets(fresh) {
    const ids = await this.marketIds(fresh);
    const ms = await Promise.all(ids.map((id) => this.market(id, fresh).catch(() => null)));
    return ms.filter(Boolean);
  }

  vault(addr, fresh) {
    const k = addr.toLowerCase();
    if (!this.vaults.has(k) || fresh) {
      const pr = this.loadVault(addr, fresh);
      this.vaults.set(k, pr);
      pr.catch(() => this.vaults.delete(k));
    }
    return this.vaults.get(k);
  }

  async loadVault(addr, fresh) {
    const v = new Contract(addr, META_ABI, this.r);
    // Caps waiting out the timelock (SubmitCap logs, then pendingCap), best
    // effort, read alongside the rest.
    const pendingP = v.queryFilter(v.filters.SubmitCap(), this.cfg.deploy_block || 0, "latest").then(async (logs) => {
      const ids = [...new Set(logs.map((l) => l.args.id.toLowerCase()))];
      return (await Promise.all(ids.map(async (id) => {
        const pc = await v.pendingCap(id);
        if (pc[1] === 0n) return null;
        const mk = await this.market(id).catch(() => null);
        return { id, cap: pc[0], validAt: pc[1], mk };
      }))).filter(Boolean);
    }).catch(() => []);
    // Step 1: the vault's own values, one batch.
    const [name, symbol, decimals, assetAddr, totalAssets, totalSupply, fee, curator, owner, guardian, timelock, wql, sql] = await Promise.all([
      v.name(), v.symbol(), v.decimals(), v.asset(), v.totalAssets(), v.totalSupply(), v.fee(), v.curator(), v.owner(), v.guardian(), v.timelock(),
      v.withdrawQueueLength(), v.supplyQueueLength()]);
    // Step 2: the asset and both queues.
    const [asset, wq, sq] = await Promise.all([
      tokenInfoB(this.env, assetAddr),
      Promise.all([...Array(Number(wql)).keys()].map((i) => v.withdrawQueue(i))),
      Promise.all([...Array(Number(sql)).keys()].map((i) => v.supplyQueue(i))),
    ]);
    const supplyIds = new Set(sq.map((x) => x.toLowerCase()));
    // Step 3 (and the markets' own two): each market, its cap and the vault's supply in it.
    const queue = await Promise.all(wq.map(async (id) => {
      const [mk, cfg, p] = await Promise.all([this.market(id, fresh), v.config(id), this.morpho.position(id, addr)]);
      const assets = toAssetsDown(p[0], mk.m.totalSupplyAssets, mk.m.totalSupplyShares);
      return { id: id.toLowerCase(), mk, cap: cfg[0], enabled: cfg[1], removableAt: cfg[2], assets, inSupplyQueue: supplyIds.has(id.toLowerCase()) };
    }));
    const pending = await pendingP;
    const allocations = queue.map((q) => ({ assets: q.assets, apy: q.mk.supplyApy }));
    const liq = queue.reduce((s, q) => s + (q.assets < q.mk.liquidity ? q.assets : q.mk.liquidity), 0n);
    return {
      address: addr, contract: v, name, symbol, decimals: Number(decimals), asset, totalAssets, totalSupply, fee, curator, owner, guardian, timelock,
      queue, supplyQueue: sq.map((x) => x.toLowerCase()), pending, liquidity: liq,
      apy: vaultApy(allocations, fee),
      apyBeforeFee: vaultApy(allocations, 0n),
      // The market new deposits go to first: its supply APY is what a first deposit earns.
      firstApy: (queue.find((q) => q.id === (sq[0] || "").toLowerCase()) || {}).mk?.supplyApy ?? null,
      collaterals: [...new Set(queue.filter((q) => !q.mk.idle && q.cap > 0n).map((q) => q.mk.coll.symbol))],
    };
  }
}
