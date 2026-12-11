// Morpho Vault V2 data for the Morpho app: the vaults VaultV2Factory created
// (CreateVaultV2 logs), each vault's roles, adapters, caps (from the
// Increase/Decrease cap logs, whose idData names what a cap is on),
// allocations to Morpho Blue markets through MorphoMarketV1AdapterV2, the
// timelocked actions waiting to be executed (Submit logs whose data still has
// an executableAt), and the APY from the allocations. Reads go through the
// page's Multicall3 batch runner (morpho-batch.js).
//
// Contract facts the app relies on (morpho-org/vault-v2, solc 0.8.28):
// - maxDeposit / maxWithdraw always return 0; what can be withdrawn now is
//   the idle asset balance plus what the liquidity adapter can pull from
//   its market.
// - Curator setters are timelocked: submit(data) records executableAt =
//   now + timelock[selector]; anyone then calls the function with the same
//   calldata once that time is reached. With a timelock of 0 both go in one
//   transaction. decreaseAbsoluteCap / decreaseRelativeCap are not timelocked.
// - allocate needs absoluteCap > 0 and a relative cap on each of the three ids
//   the market adapter returns: the adapter, the collateral token, the market.

import { Contract, Interface, AbiCoder, keccak256, ZeroAddress, getAddress, dataSlice } from "ethers";
import { tokenInfoB } from "./morpho-batch.js";
import { fmt, short } from "./common.js";

const MP = "(address loanToken, address collateralToken, address oracle, address irm, uint256 lltv)";
export const WAD = 10n ** 18n;
const YEAR = 365 * 86400;

export const V2_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function asset() view returns (address)",
  "function totalAssets() view returns (uint256)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function allowance(address owner, address spender) view returns (uint256)",
  "function convertToAssets(uint256 shares) view returns (uint256)",
  "function previewDeposit(uint256 assets) view returns (uint256)",
  "function previewWithdraw(uint256 assets) view returns (uint256)",
  "function previewRedeem(uint256 shares) view returns (uint256)",
  "function owner() view returns (address)",
  "function curator() view returns (address)",
  "function isAllocator(address) view returns (bool)",
  "function isSentinel(address) view returns (bool)",
  "function adaptersLength() view returns (uint256)",
  "function adapters(uint256) view returns (address)",
  "function isAdapter(address) view returns (bool)",
  "function allocation(bytes32 id) view returns (uint256)",
  "function absoluteCap(bytes32 id) view returns (uint256)",
  "function relativeCap(bytes32 id) view returns (uint256)",
  "function liquidityAdapter() view returns (address)",
  "function liquidityData() view returns (bytes)",
  "function timelock(bytes4 selector) view returns (uint256)",
  "function abdicated(bytes4 selector) view returns (bool)",
  "function executableAt(bytes data) view returns (uint256)",
  "function performanceFee() view returns (uint96)",
  "function performanceFeeRecipient() view returns (address)",
  "function managementFee() view returns (uint96)",
  "function managementFeeRecipient() view returns (address)",
  "function maxRate() view returns (uint64)",
  "function deposit(uint256 assets, address onBehalf) returns (uint256)",
  "function withdraw(uint256 assets, address receiver, address onBehalf) returns (uint256)",
  "function redeem(uint256 shares, address receiver, address onBehalf) returns (uint256)",
  "function setOwner(address newOwner)",
  "function setCurator(address newCurator)",
  "function setIsSentinel(address account, bool newIsSentinel)",
  "function setName(string newName)",
  "function setSymbol(string newSymbol)",
  "function submit(bytes data)",
  "function revoke(bytes data)",
  "function setIsAllocator(address account, bool newIsAllocator)",
  "function addAdapter(address account)",
  "function removeAdapter(address account)",
  "function increaseTimelock(bytes4 selector, uint256 newDuration)",
  "function decreaseTimelock(bytes4 selector, uint256 newDuration)",
  "function abdicate(bytes4 selector)",
  "function setPerformanceFee(uint256 newPerformanceFee)",
  "function setManagementFee(uint256 newManagementFee)",
  "function setPerformanceFeeRecipient(address newPerformanceFeeRecipient)",
  "function setManagementFeeRecipient(address newManagementFeeRecipient)",
  "function setReceiveSharesGate(address newReceiveSharesGate)",
  "function setSendSharesGate(address newSendSharesGate)",
  "function setReceiveAssetsGate(address newReceiveAssetsGate)",
  "function setSendAssetsGate(address newSendAssetsGate)",
  "function setAdapterRegistry(address newAdapterRegistry)",
  "function setForceDeallocatePenalty(address adapter, uint256 newForceDeallocatePenalty)",
  "function increaseAbsoluteCap(bytes idData, uint256 newAbsoluteCap)",
  "function decreaseAbsoluteCap(bytes idData, uint256 newAbsoluteCap)",
  "function increaseRelativeCap(bytes idData, uint256 newRelativeCap)",
  "function decreaseRelativeCap(bytes idData, uint256 newRelativeCap)",
  "function allocate(address adapter, bytes data, uint256 assets)",
  "function deallocate(address adapter, bytes data, uint256 assets)",
  "function setLiquidityAdapterAndData(address newLiquidityAdapter, bytes newLiquidityData)",
  "function setMaxRate(uint256 newMaxRate)",
  "event Submit(bytes4 indexed selector, bytes data, uint256 executableAt)",
  "event Revoke(address indexed sender, bytes4 indexed selector, bytes data)",
  "event Accept(bytes4 indexed selector, bytes data)",
  "event SetIsAllocator(address indexed account, bool newIsAllocator)",
  "event IncreaseAbsoluteCap(bytes32 indexed id, bytes idData, uint256 newAbsoluteCap)",
  "event DecreaseAbsoluteCap(address indexed sender, bytes32 indexed id, bytes idData, uint256 newAbsoluteCap)",
  "event IncreaseRelativeCap(bytes32 indexed id, bytes idData, uint256 newRelativeCap)",
  "event DecreaseRelativeCap(address indexed sender, bytes32 indexed id, bytes idData, uint256 newRelativeCap)",
  // ErrorsLib
  ...["Abdicated", "AbsoluteCapExceeded", "AbsoluteCapNotDecreasing", "AbsoluteCapNotIncreasing", "ApproveReturnedFalse", "ApproveReverted", "AutomaticallyTimelocked",
    "CannotReceiveShares", "CannotReceiveAssets", "CannotSendShares", "CannotSendAssets", "CapExceeded", "CastOverflow", "DataAlreadyPending", "DataNotTimelocked",
    "FeeInvariantBroken", "FeeTooHigh", "InvalidSigner", "MaxRateTooHigh", "NoCode", "NotAdapter", "NotInAdapterRegistry", "PenaltyTooHigh", "PermitDeadlineExpired",
    "RelativeCapAboveOne", "RelativeCapExceeded", "RelativeCapNotDecreasing", "RelativeCapNotIncreasing", "TimelockNotDecreasing", "TimelockNotExpired", "TimelockNotIncreasing",
    "TransferFromReturnedFalse", "TransferFromReverted", "TransferReturnedFalse", "TransferReverted", "Unauthorized", "ZeroAbsoluteCap", "ZeroAddress", "ZeroAllocation",
    "LoanAssetMismatch", "IrmMismatch", "SharePriceAboveOne"].map((e) => `error ${e}()`),
];
export const V2_FACTORY_ABI = [
  "function isVaultV2(address) view returns (bool)",
  "function vaultV2(address owner, address asset, bytes32 salt) view returns (address)",
  "function createVaultV2(address owner, address asset, bytes32 salt) returns (address)",
  "event CreateVaultV2(address indexed owner, address indexed asset, bytes32 salt, address indexed newVaultV2)",
];
export const ADAPTER_FACTORY_ABI = [
  "function morpho() view returns (address)",
  "function adaptiveCurveIrm() view returns (address)",
  "function morphoMarketV1AdapterV2(address parentVault) view returns (address)",
  "function isMorphoMarketV1AdapterV2(address) view returns (bool)",
  "function createMorphoMarketV1AdapterV2(address parentVault) returns (address)",
  "event CreateMorphoMarketV1AdapterV2(address indexed parentVault, address indexed morphoMarketV1AdapterV2)",
];
export const ADAPTER_ABI = [
  "function parentVault() view returns (address)",
  "function adapterId() view returns (bytes32)",
  "function realAssets() view returns (uint256)",
  "function adaptiveCurveIrm() view returns (address)",
  "function expectedSupplyAssets(bytes32 marketId) view returns (uint256)",
];
export const V2_IFACE = new Interface([...V2_ABI, ...V2_FACTORY_ABI.filter((x) => !x.startsWith("event")), ...ADAPTER_FACTORY_ABI.filter((x) => !x.startsWith("event")),
  "error ERC20InsufficientBalance(address sender, uint256 balance, uint256 needed)", "error ERC20InsufficientAllowance(address spender, uint256 allowance, uint256 needed)"]);

// ---------------------------------------------------------------- ids and caps

const coder = AbiCoder.defaultAbiCoder();
const MPT = `tuple${MP}`;
const mpArr = (mp) => [mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv];

/// The idData of each cap the market adapter's allocations count against
/// (MorphoMarketV1AdapterV2.ids): the adapter, the collateral token, the market.
export const idData = {
  adapter: (adapter) => coder.encode(["string", "address"], ["this", adapter]),
  collateral: (token) => coder.encode(["string", "address"], ["collateralToken", token]),
  market: (adapter, mp) => coder.encode(["string", "address", MPT], ["this/marketParams", adapter, mpArr(mp)]),
};
export const capId = (data) => keccak256(data);
/// A Morpho Blue market id (lower case) from its parameters.
export const marketIdOf = (mp) => keccak256(coder.encode(["address", "address", "address", "address", "uint256"], mpArr(mp))).toLowerCase();
/// The adapter's `data` for allocate / deallocate / the liquidity adapter: abi.encode(marketParams).
export const marketData = (mp) => coder.encode([MPT], [mpArr(mp)]);

/// What a cap's idData names: { kind: "adapter", adapter } | { kind: "collateral", token }
/// | { kind: "market", adapter, mp } | { kind: "other" }.
export function decodeIdData(data) {
  const tryDec = (types) => {
    try {
      const v = coder.decode(types, data);
      return coder.encode(types, v).toLowerCase() === String(data).toLowerCase() ? v : null;
    } catch (e) {
      return null;
    }
  };
  let v = tryDec(["string", "address", MPT]);
  if (v && v[0] === "this/marketParams") return { kind: "market", adapter: getAddress(v[1]), mp: { loanToken: v[2][0], collateralToken: v[2][1], oracle: v[2][2], irm: v[2][3], lltv: v[2][4] } };
  v = tryDec(["string", "address"]);
  if (v && v[0] === "this") return { kind: "adapter", adapter: getAddress(v[1]) };
  if (v && v[0] === "collateralToken") return { kind: "collateral", token: getAddress(v[1]) };
  return { kind: "other" };
}

/// marketParams from an adapter's data (abi.encode(marketParams)), or null.
export function decodeMarketData(data) {
  try {
    const [m] = coder.decode([MPT], data);
    return { loanToken: m[0], collateralToken: m[1], oracle: m[2], irm: m[3], lltv: m[4] };
  } catch (e) {
    return null;
  }
}

/// The curator functions behind submit / execute, in the order the app lists them.
export const TIMELOCKED = [
  ["addAdapter", "Add an adapter"], ["setIsAllocator", "Add or remove an allocator"], ["increaseAbsoluteCap", "Raise an absolute cap"],
  ["increaseRelativeCap", "Raise a relative cap"], ["removeAdapter", "Remove an adapter"], ["setPerformanceFee", "Set the performance fee"],
  ["setManagementFee", "Set the management fee"], ["setPerformanceFeeRecipient", "Set the performance fee recipient"], ["setManagementFeeRecipient", "Set the management fee recipient"],
  ["increaseTimelock", "Lengthen a timelock"], ["setReceiveSharesGate", "Set the receive-shares gate"], ["setSendSharesGate", "Set the send-shares gate"],
  ["setReceiveAssetsGate", "Set the receive-assets gate"], ["setSendAssetsGate", "Set the send-assets gate"], ["setAdapterRegistry", "Set the adapter registry"],
  ["setForceDeallocatePenalty", "Set a force-deallocate penalty"], ["abdicate", "Give up a function for good"],
];
export const selectorOf = (fn) => V2_IFACE.getFunction(fn).selector;
const BY_SELECTOR = new Map(TIMELOCKED.map(([fn, label]) => [selectorOf(fn), { fn, label }]));
export const timelockLabel = (sel) => (BY_SELECTOR.get(String(sel).toLowerCase()) || {}).label || sel;

/// The timelock that applies to `data` (submit's rule): decreaseTimelock
/// waits for the timelock of the selector it decreases.
export function timelockOf(data, timelocks) {
  const sel = dataSlice(data, 0, 4).toLowerCase();
  if (sel === selectorOf("decreaseTimelock")) return timelocks.get(dataSlice(data, 4, 8).toLowerCase()) ?? 0n;
  return timelocks.get(sel) ?? 0n;
}

/// A timelocked call in words, for the pending list and the wallet list.
/// names: { address(lower) -> text } (adapters, tokens); tok: the asset; mkName(mp) -> text.
export function describe(data, { names = {}, tok, mkName } = {}) {
  let p;
  try {
    p = V2_IFACE.parseTransaction({ data });
  } catch (e) {
    p = null;
  }
  if (!p) return `call ${dataSlice(data, 0, 4)}`;
  const nm = (a) => names[String(a).toLowerCase()] || short(a);
  const capOf = (d) => {
    const k = decodeIdData(d);
    if (k.kind === "adapter") return `adapter ${nm(k.adapter)}`;
    if (k.kind === "collateral") return `collateral ${nm(k.token)}`;
    if (k.kind === "market") return `market ${mkName ? mkName(k.mp) : short(capId(d))}`;
    return `id ${short(capId(d))}`;
  };
  const a = p.args;
  switch (p.name) {
    case "setIsAllocator": return `${a[1] ? "Add" : "Remove"} allocator ${nm(a[0])}`;
    case "addAdapter": return `Add adapter ${nm(a[0])}`;
    case "removeAdapter": return `Remove adapter ${nm(a[0])}`;
    case "increaseAbsoluteCap": return `Raise the absolute cap of ${capOf(a[0])} to ${tok ? `${fmt(a[1], tok.decimals, 2)} ${tok.symbol}` : String(a[1])}`;
    case "increaseRelativeCap": return `Raise the relative cap of ${capOf(a[0])} to ${fmt(BigInt(a[1]) * 100n, 18, 2)}%`;
    case "increaseTimelock": return `Lengthen the timelock of "${timelockLabel(a[0])}" to ${a[1]} s`;
    case "decreaseTimelock": return `Shorten the timelock of "${timelockLabel(a[0])}" to ${a[1]} s`;
    case "setPerformanceFee": return `Set the performance fee to ${fmt(BigInt(a[0]) * 100n, 18, 2)}%`;
    case "setManagementFee": return `Set the management fee to ${(Number(a[0]) * YEAR / 1e16).toFixed(2)}% a year`;
    case "abdicate": return `Give up "${timelockLabel(a[0])}" for good`;
    default: return `${p.name}(${a.map((x) => (typeof x === "string" && /^0x[0-9a-fA-F]{40}$/.test(x) ? nm(x) : String(x))).join(", ")})`;
  }
}

// ---------------------------------------------------------------- APY

/// Net APY of a Vault V2: the supply APY of the markets it is allocated to,
/// weighted by the assets in each over all its assets (idle assets earn
/// nothing), less the performance fee on that interest and the management
/// fee (per second, WAD) on the assets. null when the vault holds nothing.
export function v2Apy(totalAssets, allocations, performanceFee, managementFee) {
  const total = BigInt(totalAssets);
  if (total === 0n) return null;
  let w = 0;
  for (const a of allocations) w += Number(a.assets) * (a.apy || 0);
  const gross = w / Number(total);
  return gross * (1 - Number(BigInt(performanceFee)) / 1e18) - (Number(BigInt(managementFee)) * YEAR) / 1e18;
}
/// The management fee (per second, WAD) as a yearly fraction.
export const yearlyFee = (perSecond) => (Number(BigInt(perSecond)) * YEAR) / 1e18;
/// A yearly fraction (0.02 = 2%) as the per-second WAD the contract takes.
export const perSecondFee = (yearly) => BigInt(Math.floor((yearly * 1e18) / YEAR));

// ---------------------------------------------------------------- store

/// Vault V2 reads on top of the Morpho Store (its batch runner, markets and clock).
/// The logs of one event of `c`, decoded: [{ args, blockNumber }]. Straight
/// from the provider: ethers answers an identical eth_getLogs from the last
/// 250 ms out of its cache, which would hide a transaction just sent.
async function logsOf(env, c, ev, from) {
  const frag = c.interface.getEvent(ev);
  const raw = await env.shim.request({ method: "eth_getLogs", params: [{ address: c.target, fromBlock: "0x" + Number(from).toString(16), toBlock: "latest", topics: [frag.topicHash] }] });
  return raw.map((l) => ({ args: c.interface.parseLog({ topics: l.topics, data: l.data }).args, blockNumber: Number(l.blockNumber) }));
}

export class V2Store {
  constructor(store, cfg) {
    this.s = store;
    this.env = store.env;
    this.cfg = cfg || {};
    this.r = store.r;
    this.factory = this.cfg.factory ? new Contract(this.cfg.factory.evm, V2_FACTORY_ABI, this.r) : null;
    this.af = this.cfg.adapterFactory ? new Contract(this.cfg.adapterFactory.evm, ADAPTER_FACTORY_ABI, this.r) : null;
    this.vaults = new Map();
    this.listP = null;
    this.irmP = null;
  }

  from(part) {
    return (this.cfg[part] && this.cfg[part].deploy_block) || this.s.cfg.deploy_block || 0;
  }

  /// Vaults from CreateVaultV2 logs, oldest first: [{ address, owner, asset, salt }].
  list(fresh) {
    if (!this.factory) return Promise.resolve([]);
    if (!this.listP || fresh) {
      this.listP = logsOf(this.env, this.factory, "CreateVaultV2", this.from("factory"))
        .then((logs) => logs.map((l) => ({ address: getAddress(l.args.newVaultV2), owner: getAddress(l.args.owner), asset: getAddress(l.args.asset), salt: l.args.salt, block: l.blockNumber })));
      this.listP.catch(() => { this.listP = null; });
    }
    return this.listP;
  }

  /// The AdaptiveCurveIrm the market adapters accept (from the adapter factory), or null.
  irm() {
    if (!this.irmP) {
      this.irmP = this.af ? this.af.adaptiveCurveIrm().then(getAddress).catch(() => (this.cfg.irm ? getAddress(this.cfg.irm.evm) : null))
        : Promise.resolve(this.cfg.irm ? getAddress(this.cfg.irm.evm) : null);
    }
    return this.irmP;
  }

  vault(addr, fresh) {
    const k = addr.toLowerCase();
    if (!this.vaults.has(k) || fresh) {
      const pr = this.load(getAddress(addr), fresh);
      this.vaults.set(k, pr);
      pr.catch(() => this.vaults.delete(k));
    }
    return this.vaults.get(k);
  }

  async load(addr, fresh) {
    const v = new Contract(addr, V2_ABI, this.r);
    const from = this.from("factory");
    const logs = (ev) => logsOf(this.env, v, ev, from).catch(() => []);
    // Step 1: the vault's own values and its logs.
    const [name, symbol, decimals, assetAddr, totalAssets, totalSupply, owner, curator, perfFee, mgmtFee, perfTo, mgmtTo, nAdapters, liqAdapter, liqData, maxRate,
      submits, incAbs, decAbs, incRel, decRel, allocEv] = await Promise.all([
      v.name().catch(() => ""), v.symbol().catch(() => ""), v.decimals(), v.asset(), v.totalAssets(), v.totalSupply(), v.owner(), v.curator(),
      v.performanceFee(), v.managementFee(), v.performanceFeeRecipient(), v.managementFeeRecipient(), v.adaptersLength(), v.liquidityAdapter(), v.liquidityData(), v.maxRate(),
      logs("Submit"), logs("IncreaseAbsoluteCap"), logs("DecreaseAbsoluteCap"), logs("IncreaseRelativeCap"), logs("DecreaseRelativeCap"), logs("SetIsAllocator")]);
    const capData = new Map();
    for (const l of [...incAbs, ...decAbs, ...incRel, ...decRel]) capData.set(l.args.id.toLowerCase(), l.args.idData);
    const datas = [...new Set(submits.map((l) => l.args.data.toLowerCase()))];
    const submittedAt = new Map(submits.map((l) => [l.args.data.toLowerCase(), l.blockNumber]));
    const allocCandidates = [...new Set(allocEv.map((l) => getAddress(l.args.account)))];
    const sels = TIMELOCKED.map(([fn]) => selectorOf(fn));
    // Step 2: the asset, adapters, caps, pending data, allocators, timelocks, share price.
    const [asset, adapters, caps, pend, allocators, tl, abd, onePrice] = await Promise.all([
      tokenInfoB(this.env, assetAddr),
      Promise.all([...Array(Number(nAdapters)).keys()].map((i) => v.adapters(i).then(getAddress))),
      Promise.all([...capData].map(async ([id, data]) => {
        const [abs, rel, alloc] = await Promise.all([v.absoluteCap(id), v.relativeCap(id), v.allocation(id)]);
        return { id, data, what: decodeIdData(data), absoluteCap: abs, relativeCap: rel, allocation: alloc };
      })),
      Promise.all(datas.map(async (d) => ({ data: d, executableAt: await v.executableAt(d), block: submittedAt.get(d) }))),
      Promise.all(allocCandidates.map(async (a) => ((await v.isAllocator(a)) ? a : null))).then((x) => x.filter(Boolean)),
      Promise.all(sels.map((s) => v.timelock(s))),
      Promise.all(sels.map((s) => v.abdicated(s).catch(() => false))),
      v.convertToAssets(10n ** BigInt(decimals)),
    ]);
    const idleAssets = await asset.contract.balanceOf(addr).catch(() => null);
    const timelocks = new Map(sels.map((s, i) => [s.toLowerCase(), tl[i]]));
    const abdicated = new Set(sels.filter((s, i) => abd[i]).map((s) => s.toLowerCase()));
    // Step 3: the adapters (market adapters: realAssets, id) and each market cap's market and position.
    const [adapterInfo, markets] = await Promise.all([
      Promise.all(adapters.map(async (a) => {
        const c = new Contract(a, ADAPTER_ABI, this.r);
        const [isMarket, realAssets, adapterId] = await Promise.all([
          this.af ? this.af.isMorphoMarketV1AdapterV2(a).catch(() => false) : false, c.realAssets().catch(() => null), c.adapterId().catch(() => null)]);
        return { address: a, contract: c, isMarket, realAssets, adapterId };
      })),
      Promise.all(caps.filter((c) => c.what.kind === "market").map(async (c) => {
        const { mp, adapter } = c.what;
        const mkId = marketIdOf(mp);
        const [mk, assets] = await Promise.all([
          this.s.market(mkId, fresh).catch(() => null),
          new Contract(adapter, ADAPTER_ABI, this.r).expectedSupplyAssets(mkId).catch(() => c.allocation),
        ]);
        return { ...c, mkId, mp, adapter, mk, assets };
      })),
    ]);
    const now = await this.s.clock();
    const pending = pend.filter((p) => p.executableAt > 0n).map((p) => ({ ...p, ready: p.executableAt <= now }));
    // Withdrawable now: idle assets, plus what the liquidity adapter can take out of its market.
    const liqMp = liqAdapter !== ZeroAddress ? decodeMarketData(liqData) : null;
    const liqId = liqMp ? marketIdOf(liqMp) : null;
    const liqMarket = liqMp ? markets.find((m) => m.adapter === getAddress(liqAdapter) && m.mkId === liqId) || null : null;
    const fromMarket = liqMarket && liqMarket.mk ? (liqMarket.assets < liqMarket.mk.liquidity ? liqMarket.assets : liqMarket.mk.liquidity) : 0n;
    const allocations = markets.filter((m) => m.mk).map((m) => ({ assets: m.assets, apy: m.mk.supplyApy }));
    const firstApy = liqMarket && liqMarket.mk ? liqMarket.mk.supplyApy : null;
    return {
      v2: true, address: addr, contract: v, name, symbol, decimals: Number(decimals), asset, totalAssets, totalSupply, owner: getAddress(owner), curator: getAddress(curator),
      performanceFee: perfFee, managementFee: mgmtFee, performanceFeeRecipient: perfTo, managementFeeRecipient: mgmtTo, maxRate,
      adapters: adapterInfo, liquidityAdapter: getAddress(liqAdapter), liquidityData: liqData, liquidityMarket: liqMarket, caps, markets, pending, allocators,
      timelocks, abdicated, sharePrice: onePrice, idle: idleAssets, liquidity: (idleAssets ?? 0n) + fromMarket,
      apy: v2Apy(totalAssets, allocations, perfFee, mgmtFee),
      firstApy: firstApy === null ? null : firstApy * (1 - Number(BigInt(perfFee)) / 1e18) - yearlyFee(mgmtFee),
      collaterals: [...new Map(markets.filter((m) => m.mk && !m.mk.idle && m.absoluteCap > 0n).map((m) => [m.mk.coll.symbol, m.mk.coll])).values()],
    };
  }
}

/// A Vault V2's display name: its name, else "Vault V2 0x1234…abcd".
export const v2Name = (v) => v.name || `Vault V2 ${short(v.address)}`;
