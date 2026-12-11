// Browser tests of Morpho Vault V2 in the Morpho app (/apps/morpho/: Earn,
// the Vault V2 page, Curate) against test/mockchain.mjs. VaultV2Factory,
// VaultV2, MorphoMarketV1AdapterV2Factory, the adapter, Morpho Blue's supply
// and withdraw and tUSD are JS models of the contracts (morpho-org/vault-v2
// at the Sourcify match of the catalog entries: the same roles, timelocks,
// caps on three ids, liquidity adapter and share math), so every wallet
// transaction the page sends is decoded, checked and applied, and the page
// is checked again on what it reads back. A call that would revert on chain
// reverts here (starknet_estimateFee fails, the state is restored).
//
//   node test/vault2-e2e.mjs [site data dir] [--shots DIR]
//
// World: tUSD (18 decimals), native STRK; one Morpho Blue market STRK/tUSD
// (AdaptiveCurveIrm at a fixed 5% APR rate, LLTV 77%, oracle 0.5 tUSD per
// STRK) with 900,000 tUSD supplied by others and 500,000 borrowed. Another
// account owns, curates and allocates "hyperdrive tUSD Vault V2": 120,000
// tUSD deposited, 100,000 allocated to the market (its liquidity market),
// a 3-day timelock on addAdapter and one adapter addition pending. The test
// account holds 300 of its shares and 5,000 tUSD.

import { chromium } from "playwright-core";
import { snap, compactLayouts, desktopLayout } from "./layout.mjs";
import { axeCheck } from "./axe.mjs";
import assert from "node:assert/strict";
import * as fs from "node:fs";
import { mkdtempSync, mkdirSync, writeFileSync, rmSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, getAddress, toBeHex, id as topicOf } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import { serveSite, txModels, evmCallsOf, openPage, connect, mockData } from "./apptest.mjs";
import { V2_ABI, V2_FACTORY_ABI, ADAPTER_FACTORY_ABI, ADAPTER_ABI, idData, capId, marketData, decodeMarketData, marketIdOf, selectorOf } from "../src/apps/morpho-v2.js";
import { toSharesDown, toSharesUp, toAssetsDown, accrue, supplyApy } from "../src/apps/morpho-math.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
const data = args.find((a, i) => !a.startsWith("--") && args[i - 1] !== "--shots") || join(SITE, "sample-data");
if (shots) mkdirSync(shots, { recursive: true });
const tmp = mkdtempSync(join(tmpdir(), "hd-vault2-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

// ---------------------------------------------------------------- addresses and state

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = getAddress("0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0"));
const HEAD = 19400000, NOW = 1765000000n, E18 = 10n ** 18n, WAD = E18, SH = 10n ** 6n, DAY = 86400n;
const addr = (k) => getAddress("0x" + k.toString(16).padStart(40, "0"));
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const lc = (a) => String(a).toLowerCase();
const OTHER = addr(0xa11cen), OTHER2 = addr(0xb0bn);
const TUSD = addr(0x1001n), ORACLE = addr(0x1003n), IRM = addr(0x1004n), MORPHO = addr(0x5001n), FAUCET = addr(0x3001n), MC = addr(0x6001n);
const V2F = addr(0x7001n), AF = addr(0x7002n);
const VSLOTS = [1, 2, 3, 4].map((i) => addr(0x8000n + BigInt(i))), ASLOTS = [1, 2, 3, 4].map((i) => addr(0x9000n + BigInt(i)));
const SNOF = new Map([[TUSD, 0x1001n], [ORACLE, 0x1003n], [IRM, 0x1004n], [MORPHO, 0x5001n], [FAUCET, 0x3001n], [MC, 0x6001n], [V2F, 0x7001n], [AF, 0x7002n],
  ...VSLOTS.map((a, i) => [a, 0x8001n + BigInt(i)]), ...ASLOTS.map((a, i) => [a, 0x9001n + BigInt(i)])]);
const snOf = (a) => sn(SNOF.get(getAddress(a)));

const SLUGS = ["morpho-blue", "metamorpho-steakhouse-usdc", "morpho-vault-v2-factory", "morpho-market-v1-adapter-v2-factory", "morpho-adaptive-curve-irm"];
function stateDir(name, withV2) {
  const dir = join(tmp, name);
  mkdirSync(dir);
  const st = (a) => ({ address: snOf(a), evm_address: a, deploy_block: HEAD - 1000 });
  writeFileSync(join(dir, "mock.json"), JSON.stringify({ chain_id: NET, contracts: {
    "morpho-blue": st(MORPHO), "faucet-tusd": st(FAUCET), "test-usd": st(TUSD), multicall3: st(MC), "morpho-adaptive-curve-irm": st(IRM),
    ...(withV2 ? { "morpho-vault-v2-factory": st(V2F), "morpho-market-v1-adapter-v2-factory": st(AF) } : {}),
  } }));
  return dir;
}
const dataDir = join(tmp, "data");
const NET = mockData(data, dataDir, { registry: REG, slugs: SLUGS,
  catalog: [["morpho-vault-v2-factory", "VaultV2Factory", "Morpho"], ["morpho-market-v1-adapter-v2-factory", "MorphoMarketV1AdapterV2Factory", "Morpho"]] }, fs);

// ---------------------------------------------------------------- the models

const MPT = [TUSD, null, ORACLE, IRM, 77n * 10n ** 16n];
let NSTRK;
const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;
{
  const NSTRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
  NSTRK = addr(NSTRK_SN & ((1n << 160n) - 1n));
  const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));
  chain.native(NSTRK_SN, NSTRK, { symbol: () => [shortStr("STRK")], name: () => [shortStr("Starknet Token")], decimals: () => [18n], balance_of: () => [1000n * E18, 0n], allowance: () => [0n, 0n], total_supply: () => [10n ** 9n * E18, 0n] });
  MPT[1] = NSTRK;
}
const MP = { loanToken: MPT[0], collateralToken: MPT[1], oracle: MPT[2], irm: MPT[3], lltv: MPT[4] };
const MKID = marketIdOf(MP);

let W = {
  now: NOW,
  bal: new Map([[lc(ME), 5000n * E18], [lc(OTHER), 120000n * E18]]),
  allow: new Map(),
  market: { tsa: 900000n * E18, tss: 900000n * E18 * SH, tba: 500000n * E18, tbs: 500000n * E18 * SH },
  pos: new Map([["others", 900000n * E18 * SH]]),
  vaults: new Map(), adapters: new Map(), adapterOf: new Map(), created: new Map(), claimed: false,
};
const snapshot = () => structuredClone(W);
const restore = (s) => { W = s; };

const V2I = new Interface([...V2_ABI, "event SetCurator(address indexed newCurator)", "event AddAdapter(address indexed account)", "event IncreaseTimelock(bytes4 indexed selector, uint256 newDuration)",
  "event SetLiquidityAdapterAndData(address indexed sender, address indexed newLiquidityAdapter, bytes indexed newLiquidityData)", "event Deposit(address indexed sender, address indexed onBehalf, uint256 assets, uint256 shares)"]);
const FI = new Interface(V2_FACTORY_ABI), AFI = new Interface(ADAPTER_FACTORY_ABI), ADI = new Interface(ADAPTER_ABI);
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function totalSupply() view returns (uint256)", "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)", "function transfer(address,uint256) returns (bool)"];
const TI = new Interface(ERC20);
const fail = (name) => { throw { revert: V2I.encodeErrorResult(name, []) }; };
const bal = (a) => W.bal.get(lc(a)) ?? 0n;
const move = (from, to, v) => {
  if (bal(from) < v) throw { revert: "0x4e487b710000000000000000000000000000000000000000000000000000000000000011" };
  W.bal.set(lc(from), bal(from) - v);
  W.bal.set(lc(to), bal(to) + v);
};
const vaultOf = (a) => W.vaults.get(lc(a));
const capOf = (v, id) => { const k = lc(id); if (!v.caps.has(k)) v.caps.set(k, { abs: 0n, rel: 0n, alloc: 0n }); return v.caps.get(k); };
const previewDeposit = (v, a) => (a * (v.supply + 1n)) / (v.ta + 1n);
const previewRedeem = (v, s) => (s * (v.ta + 1n)) / (v.supply + 1n);
const previewWithdraw = (v, a) => { const num = a * (v.supply + 1n), den = v.ta + 1n; return (num + den - 1n) / den; };
const expected = (ad) => toAssetsDown(ad.shares ?? 0n, W.market.tsa, W.market.tss);

function newVault(owner, asset) {
  return { owner, asset, name: "", symbol: "", curator: addr(0n), allocators: new Set(), adapters: [], caps: new Map(), tl: new Map(), exec: new Map(),
    supply: 0n, ta: 0n, shares: new Map(), allow: new Map(), liq: addr(0n), liqData: "0x" };
}

function allocateInternal(v, va, adapter, d, assets, emit, first) {
  if (!v.adapters.includes(getAddress(adapter))) fail("NotAdapter");
  const ad = W.adapters.get(lc(adapter));
  const mp = decodeMarketData(d);
  if (lc(mp.loanToken) !== lc(v.asset)) fail("LoanAssetMismatch");
  if (lc(mp.irm) !== lc(IRM)) fail("IrmMismatch");
  if (marketIdOf(mp) !== MKID) throw { revert: "0x" };
  move(va, adapter, assets);
  if (assets > 0n) {
    const sh = toSharesDown(assets, W.market.tsa, W.market.tss);
    W.market.tsa += assets; W.market.tss += sh;
    W.pos.set(lc(adapter), (W.pos.get(lc(adapter)) ?? 0n) + sh);
    ad.shares = (ad.shares ?? 0n) + sh;
    move(adapter, MORPHO, assets);
  }
  const ids = [capId(idData.adapter(adapter)), capId(idData.collateral(mp.collateralToken)), capId(idData.market(adapter, mp))];
  const old = capOf(v, ids[2]).alloc, now = expected(ad), change = now - old;
  for (const id of ids) {
    const c = capOf(v, id);
    c.alloc += change;
    if (c.abs === 0n) fail("ZeroAbsoluteCap");
    if (c.alloc > c.abs) fail("AbsoluteCapExceeded");
    if (c.rel !== WAD && c.alloc > (first * c.rel) / WAD) fail("RelativeCapExceeded");
  }
  void emit;
}

function deallocateInternal(v, va, adapter, d, assets) {
  if (!v.adapters.includes(getAddress(adapter))) fail("NotAdapter");
  const ad = W.adapters.get(lc(adapter));
  const mp = decodeMarketData(d);
  if (assets > W.market.tsa - W.market.tba) throw { revert: "0x08c379a0" + coder.encode(["string"], ["insufficient liquidity"]).slice(2) };
  const sh = toSharesUp(assets, W.market.tsa, W.market.tss);
  W.market.tsa -= assets; W.market.tss -= sh; ad.shares -= sh;
  W.pos.set(lc(adapter), (W.pos.get(lc(adapter)) ?? 0n) - sh);
  move(MORPHO, adapter, assets);
  const ids = [capId(idData.adapter(adapter)), capId(idData.collateral(mp.collateralToken)), capId(idData.market(adapter, mp))];
  const old = capOf(v, ids[2]).alloc, change = expected(ad) - old;
  for (const id of ids) { const c = capOf(v, id); if (c.alloc === 0n) fail("ZeroAllocation"); c.alloc += change; }
  move(adapter, va, assets);
}

function vaultApply(sender, va, data, emit) {
  const v = vaultOf(va);
  const p = V2I.parseTransaction({ data });
  const a = p.args;
  const ev = (name, vals) => { const l = V2I.encodeEventLog(name, vals); emit(snOf(va), l.topics, l.data); };
  const isOwner = lc(sender) === lc(v.owner), isCurator = lc(sender) === lc(v.curator), isAlloc = v.allocators.has(lc(sender));
  const timelocked = () => {
    const k = lc(data), at = v.exec.get(k) ?? 0n;
    if (at === 0n) fail("DataNotTimelocked");
    if (W.now < at) fail("TimelockNotExpired");
    v.exec.delete(k);
    ev("Accept", [data.slice(0, 10), data]);
  };
  switch (p.name) {
    case "setName": if (!isOwner) fail("Unauthorized"); v.name = a[0]; return;
    case "setSymbol": if (!isOwner) fail("Unauthorized"); v.symbol = a[0]; return;
    case "setCurator": if (!isOwner) fail("Unauthorized"); v.curator = getAddress(a[0]); ev("SetCurator", [a[0]]); return;
    case "submit": {
      if (!isCurator) fail("Unauthorized");
      const d = lc(a[0]);
      if (v.exec.get(d)) fail("DataAlreadyPending");
      const sel = d.slice(0, 10);
      const t = sel === lc(selectorOf("decreaseTimelock")) ? v.tl.get("0x" + d.slice(10, 18)) ?? 0n : v.tl.get(sel) ?? 0n;
      v.exec.set(d, W.now + t);
      ev("Submit", [sel, a[0], W.now + t]);
      return;
    }
    case "revoke": {
      if (!isCurator) fail("Unauthorized");
      if (!v.exec.get(lc(a[0]))) fail("DataNotTimelocked");
      v.exec.delete(lc(a[0]));
      ev("Revoke", [sender, a[0].slice(0, 10), a[0]]);
      return;
    }
    case "setIsAllocator": timelocked(); if (a[1]) v.allocators.add(lc(a[0])); else v.allocators.delete(lc(a[0])); ev("SetIsAllocator", [a[0], a[1]]); return;
    case "addAdapter": timelocked(); if (!v.adapters.includes(getAddress(a[0]))) v.adapters.push(getAddress(a[0])); ev("AddAdapter", [a[0]]); return;
    case "increaseTimelock": {
      timelocked();
      if (lc(a[0]) === lc(selectorOf("decreaseTimelock"))) fail("AutomaticallyTimelocked");
      if (a[1] < (v.tl.get(lc(a[0])) ?? 0n)) fail("TimelockNotIncreasing");
      v.tl.set(lc(a[0]), a[1]);
      ev("IncreaseTimelock", [a[0], a[1]]);
      return;
    }
    case "increaseAbsoluteCap": {
      timelocked();
      const id = capId(a[0]), c = capOf(v, id);
      if (a[1] < c.abs) fail("AbsoluteCapNotIncreasing");
      c.abs = a[1];
      ev("IncreaseAbsoluteCap", [id, a[0], a[1]]);
      return;
    }
    case "decreaseAbsoluteCap": {
      if (!isCurator) fail("Unauthorized");
      const id = capId(a[0]), c = capOf(v, id);
      if (a[1] > c.abs) fail("AbsoluteCapNotDecreasing");
      c.abs = a[1];
      ev("DecreaseAbsoluteCap", [sender, id, a[0], a[1]]);
      return;
    }
    case "increaseRelativeCap": {
      timelocked();
      if (a[1] > WAD) fail("RelativeCapAboveOne");
      const id = capId(a[0]), c = capOf(v, id);
      if (a[1] < c.rel) fail("RelativeCapNotIncreasing");
      c.rel = a[1];
      ev("IncreaseRelativeCap", [id, a[0], a[1]]);
      return;
    }
    case "allocate": if (!isAlloc) fail("Unauthorized"); allocateInternal(v, va, a[0], a[1], a[2], emit, v.ta); return;
    case "setLiquidityAdapterAndData": if (!isAlloc) fail("Unauthorized"); v.liq = getAddress(a[0]); v.liqData = a[1]; return;
    case "deposit": {
      const first = v.ta;
      const sh = previewDeposit(v, a[0]);
      const k = `${lc(sender)}:${lc(va)}`;
      if ((W.allow.get(k) ?? 0n) < a[0]) fail("TransferFromReverted");
      W.allow.set(k, W.allow.get(k) - a[0]);
      move(sender, va, a[0]);
      v.shares.set(lc(a[1]), (v.shares.get(lc(a[1])) ?? 0n) + sh);
      v.supply += sh; v.ta += a[0];
      ev("Deposit", [sender, a[1], a[0], sh]);
      if (v.liq !== addr(0n)) allocateInternal(v, va, v.liq, v.liqData, a[0], emit, first);
      return;
    }
    case "withdraw": case "redeem": {
      const [assets, sh] = p.name === "withdraw" ? [a[0], previewWithdraw(v, a[0])] : [previewRedeem(v, a[0]), a[0]];
      const idle = bal(va);
      if (assets > idle && v.liq !== addr(0n)) deallocateInternal(v, va, v.liq, v.liqData, assets - idle);
      if (lc(sender) !== lc(a[2])) fail("Unauthorized");
      const mine = v.shares.get(lc(a[2])) ?? 0n;
      if (mine < sh) throw { revert: "0x4e487b710000000000000000000000000000000000000000000000000000000000000011" };
      v.shares.set(lc(a[2]), mine - sh);
      v.supply -= sh; v.ta -= assets;
      move(va, a[1], assets);
      return;
    }
    default: throw { revert: "0x" };
  }
}

function apply(sender, toAlias, data, emit) {
  const to = getAddress(toBeHex(toAlias, 20));
  if (to === TUSD) {
    const p = TI.parseTransaction({ data });
    if (p.name === "approve") { W.allow.set(`${lc(sender)}:${lc(p.args[0])}`, p.args[1]); return; }
    if (p.name === "transfer") { move(sender, p.args[0], p.args[1]); return; }
    throw { revert: "0x" };
  }
  if (to === FAUCET) { W.claimed = true; W.bal.set(lc(sender), bal(sender) + 1000n * E18); return; }
  if (to === V2F) {
    const p = FI.parseTransaction({ data });
    const key = `${lc(p.args[0])}:${lc(p.args[1])}:${lc(p.args[2])}`;
    if (W.created.has(key)) throw { revert: "0x" };
    const va = VSLOTS[W.vaults.size];
    W.vaults.set(lc(va), newVault(getAddress(p.args[0]), getAddress(p.args[1])));
    W.created.set(key, va);
    const l = FI.encodeEventLog("CreateVaultV2", [p.args[0], p.args[1], p.args[2], va]);
    emit(snOf(V2F), l.topics, l.data);
    return;
  }
  if (to === AF) {
    const p = AFI.parseTransaction({ data });
    if (W.adapterOf.has(lc(p.args[0]))) throw { revert: "0x" };
    const ad = ASLOTS[W.adapters.size];
    W.adapters.set(lc(ad), { vault: getAddress(p.args[0]), shares: 0n });
    W.adapterOf.set(lc(p.args[0]), ad);
    const l = AFI.encodeEventLog("CreateMorphoMarketV1AdapterV2", [p.args[0], ad]);
    emit(snOf(AF), l.topics, l.data);
    return;
  }
  if (vaultOf(to)) return vaultApply(sender, to, data, emit);
  throw { revert: "0x" };
}
const models = txModels(chain, { apply, snapshot, restore, sender: ME });
void models;

// Views. Contracts not created yet answer nothing (an empty revert).
chain.contract(snOf(TUSD), TUSD, handler(ERC20, {
  symbol: () => ["tUSD"], name: () => ["hyperdrive Test USD"], decimals: () => [18], balanceOf: ([a]) => [bal(a)], totalSupply: () => [10n ** 9n * E18],
  allowance: ([o, s]) => [W.allow.get(`${lc(o)}:${lc(s)}`) ?? 0n],
}, chain));
const MPS = "(address,address,address,address,uint256)";
chain.contract(snOf(MORPHO), MORPHO, handler([`function idToMarketParams(bytes32) view returns ${MPS}`, "function market(bytes32) view returns (uint128,uint128,uint128,uint128,uint128,uint128)",
  "function position(bytes32,address) view returns (uint256,uint128,uint128)"], {
  idToMarketParams: ([id]) => (lc(id) === MKID ? MPT : [addr(0n), addr(0n), addr(0n), addr(0n), 0n]),
  market: ([id]) => (lc(id) === MKID ? [W.market.tsa, W.market.tss, W.market.tba, W.market.tbs, W.now, 0n] : [0n, 0n, 0n, 0n, 0n, 0n]),
  position: ([id, u]) => [lc(id) === MKID ? W.pos.get(lc(u)) ?? 0n : 0n, 0n, 0n],
}, chain));
chain.log(snOf(MORPHO), [topicOf(`CreateMarket(bytes32,${MPS})`), MKID], coder.encode(["address", "address", "address", "address", "uint256"], MPT), HEAD - 50);
chain.contract(snOf(ORACLE), ORACLE, handler(["function price() view returns (uint256)"], { price: () => [5n * 10n ** 35n] }, chain));
chain.contract(snOf(IRM), IRM, handler([`function borrowRateView(${MPS},(uint128,uint128,uint128,uint128,uint128,uint128)) view returns (uint256)`], { borrowRateView: () => [1585489599n] }, chain));
chain.contract(snOf(FAUCET), FAUCET, handler(["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)", "function cooldown(address) view returns (uint256)"],
  { token: () => [TUSD], amount: () => [1000n * E18], period: () => [86400n], cooldown: () => [W.claimed ? 82800n : 0n] }, chain));
chain.contract(snOf(MC), MC, handler(["function aggregate3((address target, bool allowFailure, bytes callData)[] calls) payable returns ((bool success, bytes returnData)[] returnData)"], {
  aggregate3: ([calls]) => [calls.map(([target, , d]) => {
    const c = chain.bySn.get(chain.byAlias.get(BigInt(target)));
    if (!c || c.native) return [false, "0x"];
    try { return [true, c.handler(d)]; } catch (e) { return [false, "0x"]; }
  })],
}, chain));
chain.contract(snOf(V2F), V2F, handler(V2_FACTORY_ABI.filter((x) => !x.startsWith("event")), {
  isVaultV2: ([a]) => [!!vaultOf(a)],
  vaultV2: ([o, a, s]) => [W.created.get(`${lc(o)}:${lc(a)}:${lc(s)}`) ?? addr(0n)],
}, chain));
chain.contract(snOf(AF), AF, handler(ADAPTER_FACTORY_ABI.filter((x) => !x.startsWith("event")), {
  morpho: () => [MORPHO], adaptiveCurveIrm: () => [IRM], morphoMarketV1AdapterV2: ([v]) => [W.adapterOf.get(lc(v)) ?? addr(0n)], isMorphoMarketV1AdapterV2: ([a]) => [W.adapters.has(lc(a))],
}, chain));
const none = { revert: "0x" };
for (const va of VSLOTS) {
  const v = () => vaultOf(va);
  const live = (f) => (args) => (v() ? f(v(), args) : none);
  chain.contract(snOf(va), va, handler(V2_ABI.filter((x) => x.startsWith("function") && x.includes(" view ")), {
    name: live((x) => [x.name]), symbol: live((x) => [x.symbol]), decimals: live(() => [18]), asset: live((x) => [x.asset]), totalAssets: live((x) => [x.ta]), totalSupply: live((x) => [x.supply]),
    balanceOf: live((x, [a]) => [x.shares.get(lc(a)) ?? 0n]), allowance: live(() => [0n]), convertToAssets: live((x, [s]) => [previewRedeem(x, s)]),
    previewDeposit: live((x, [a]) => [previewDeposit(x, a)]), previewWithdraw: live((x, [a]) => [previewWithdraw(x, a)]), previewRedeem: live((x, [s]) => [previewRedeem(x, s)]),
    owner: live((x) => [x.owner]), curator: live((x) => [x.curator]), isAllocator: live((x, [a]) => [x.allocators.has(lc(a))]), isSentinel: live(() => [false]),
    adaptersLength: live((x) => [BigInt(x.adapters.length)]), adapters: live((x, [i]) => [x.adapters[Number(i)]]), isAdapter: live((x, [a]) => [x.adapters.includes(getAddress(a))]),
    allocation: live((x, [id]) => [capOf(x, id).alloc]), absoluteCap: live((x, [id]) => [capOf(x, id).abs]), relativeCap: live((x, [id]) => [capOf(x, id).rel]),
    liquidityAdapter: live((x) => [x.liq]), liquidityData: live((x) => [x.liqData]), timelock: live((x, [s]) => [x.tl.get(lc(s)) ?? 0n]), abdicated: live(() => [false]),
    executableAt: live((x, [d]) => [x.exec.get(lc(d)) ?? 0n]), performanceFee: live(() => [0n]), performanceFeeRecipient: live(() => [addr(0n)]), managementFee: live(() => [0n]),
    managementFeeRecipient: live(() => [addr(0n)]), maxRate: live(() => [0n]),
  }, chain));
}
for (const ad of ASLOTS) {
  const x = () => W.adapters.get(lc(ad));
  const live = (f) => (args) => (x() ? f(x(), args) : none);
  chain.contract(snOf(ad), ad, handler(ADAPTER_ABI, {
    parentVault: live((a) => [a.vault]), adapterId: live(() => [capId(idData.adapter(ad))]), realAssets: live((a) => [expected(a)]), adaptiveCurveIrm: live(() => [IRM]),
    expectedSupplyAssets: live((a, [id]) => [lc(id) === MKID ? expected(a) : 0n]),
  }, chain));
}
// Block timestamps follow the models' clock.
const answer0 = chain.answer.bind(chain);
chain.answer = (m, p) => (m === "starknet_getBlockWithTxHashes" ? { ...answer0(m, p), timestamp: Number(W.now) } : answer0(m, p));

// ---------------------------------------------------------------- the seeded vault

const noEmit = (snAddr, topics, d) => chain.log(snAddr, topics, d, HEAD - 200);
const seed = (from, to, fn, a, iface = V2I) => apply(from, BigInt(to), iface.encodeFunctionData(fn, a), noEmit);
const tlx = (from, va, fn, a) => { const d = V2I.encodeFunctionData(fn, a); seed(from, va, "submit", [d]); apply(from, BigInt(va), d, noEmit); };
seed(OTHER, V2F, "createVaultV2", [OTHER, TUSD, "0x" + "00".repeat(31) + "01"], FI);
const V0 = VSLOTS[0];
seed(OTHER, V0, "setName", ["hyperdrive tUSD Vault V2"]);
seed(OTHER, V0, "setSymbol", ["hdtUSDv2"]);
seed(OTHER, V0, "setCurator", [OTHER]);
tlx(OTHER, V0, "setIsAllocator", [OTHER, true]);
seed(OTHER, AF, "createMorphoMarketV1AdapterV2", [V0], AFI);
const A0 = ASLOTS[0];
tlx(OTHER, V0, "addAdapter", [A0]);
for (const d of [idData.adapter(A0), idData.collateral(NSTRK), idData.market(A0, MP)]) {
  tlx(OTHER, V0, "increaseAbsoluteCap", [d, 1000000n * E18]);
  tlx(OTHER, V0, "increaseRelativeCap", [d, WAD]);
}
seed(OTHER, TUSD, "approve", [V0, 120000n * E18], TI);
seed(OTHER, V0, "deposit", [120000n * E18, OTHER]);
seed(OTHER, V0, "allocate", [A0, marketData(MP), 100000n * E18]);
seed(OTHER, V0, "setLiquidityAdapterAndData", [A0, marketData(MP)]);
seed(ME, TUSD, "approve", [V0, 300n * E18], TI);
seed(ME, V0, "deposit", [300n * E18, ME]);
tlx(OTHER, V0, "increaseTimelock", [selectorOf("addAdapter"), 3n * DAY]);
seed(OTHER, V0, "submit", [V2I.encodeFunctionData("addAdapter", [OTHER2])]);
assert.equal(W.market.tsa, 1000300n * E18);
assert.equal(bal(V0), 20000n * E18);

// ---------------------------------------------------------------- site and browser

const out = join(tmp, "site");
const site = await serveSite({ data: dataDir, state: stateDir("state", true), out });
{
  const home = readFileSync(join(out, "index.html"), "utf8"), apps = readFileSync(join(out, "apps", "index.html"), "utf8");
  assert.match(home, /Vault V2 factories/);
  assert.match(home, /href="\/apps\/morpho\/#curate"/);
  assert.match(apps, /Vault V2/);
}
ok("the home page lists the Vault V2 factories with a link to Curate; /apps/ mentions Vault V2 on the Morpho card");
const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
const open = (path, o = {}) => openPage(browser, site.base, chain, path, { account: ACCOUNT, errors, ...o });
const shot = async (pg, name) => { if (shots) await snap(pg, shots, name); };
const vlist = (pg) => pg.locator(".txlist .pill.ok").count();
/// Click `btn`; wait for the one wallet transaction it sends to succeed; its EVM calls, parsed.
async function oneTx(pg, btn, iface = V2I) {
  const k = chain.sent.length;
  const oks = await vlist(pg);
  await pg.locator(btn).first().click();
  await pg.waitForFunction((n) => document.querySelectorAll(".txlist .pill.ok").length > n, oks, { timeout: 20000 });
  assert.equal(chain.sent.length, k + 1, "exactly one wallet transaction");
  return evmCallsOf(chain, chain.sent.at(-1)).map((c) => {
    const to = getAddress(toBeHex(c.to, 20));
    const ifc = to === TUSD ? TI : to === V2F ? FI : to === AF ? AFI : iface;
    return { to, tx: c.data ? ifc.parseTransaction({ data: c.data }) : null };
  });
}
const settle = (pg) => pg.waitForFunction(() => !document.querySelector(".mview [aria-busy='true']"), null, { timeout: 20000 });
const mkt = supplyApy(1585489599n, accrue({ totalSupplyAssets: 1000300n * E18, totalSupplyShares: 0n, totalBorrowAssets: 500000n * E18, totalBorrowShares: 0n, lastUpdate: NOW, fee: 0n }, 1585489599n, NOW));
const vapy = mkt * (100300 / 120300);
const pctTxt = (x) => `${(x * 100).toFixed(2)}%`;

// ---------------------------------------------------------------- Earn

let p = await open("/apps/morpho/");
await p.waitForSelector(".mtable tbody tr:has-text('hyperdrive tUSD Vault V2')");
let row = await p.locator(".mtable tbody tr:has-text('hyperdrive tUSD Vault V2')").innerText();
for (const re of [/V2/, /120,300 tUSD/, /STRK/, new RegExp(pctTxt(vapy).replace(".", "\\."))]) assert.match(row, re);
assert.match(await p.locator(".mnav").innerText(), /Curate/);
ok(`earn: the Vault V2 row (V2 chip, 120,300 tUSD, STRK collateral, APY ${pctTxt(vapy)} = market ${pctTxt(mkt)} x 100,300 / 120,300 allocated); Curate tab`);
await connect(p);
await p.waitForSelector(".mtable tbody tr:has-text('300 tUSD')");
ok("earn: your deposit 300 tUSD once connected");
await shot(p, "earn-desktop");
await desktopLayout(p, "earn");
await compactLayouts(p, "earn");
await p.close();

// ---------------------------------------------------------------- the vault page

p = await open(`/apps/morpho/#vault/${lc(V0)}`);
await p.waitForSelector(".mcard [data-mode='redeem']");
let page = await p.locator(".mpage").innerText();
for (const re of [/Vault V2/, /120,300 tUSD/, /Share price/, /1 hdtUSDv2 = 1 tUSD/, /STRK \/ tUSD/, /100,300 tUSD/, /1,000,000 tUSD/, /100%/, /Idle tUSD/, /20,000 tUSD/,
  /Adapters/, /Morpho Market V1 adapter/, /Pending actions/, /Add adapter/, /in 3 d/, /Allocators/, /Liquidity market/]) assert.match(page, re);
assert.match(page, /liquidity market/);
ok("vault page: total deposits, share price, allocation 100,300 in STRK / tUSD with its absolute and relative caps, idle 20,000, the adapter, the pending adapter addition (in 3 d), roles");
await connect(p);
await p.waitForSelector(".mmain .tiles > .tile:has-text('300 tUSD')");
assert.match(await p.locator(".mpermit").innerText(), /Permit\s+is not offered: it needs an Ethereum signature/);
await p.locator(".mcard input").first().fill("100");
await p.waitForSelector(".mcard .mprev:has-text('400 tUSD')");
assert.match(await p.locator(".mcard .mprev").innerText(), /supplied to STRK \/ tUSD/);
let d = await oneTx(p, ".mcard .mbtn");
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[TUSD, "approve"], [V0, "deposit"]]);
assert.equal(d[0].tx.args[0], V0);
assert.equal(d[0].tx.args[1], 100n * E18);
assert.deepEqual([d[1].tx.args[0], d[1].tx.args[1]], [100n * E18, ME]);
assert.equal(W.market.tsa, 1000400n * E18, "the deposit went to the liquidity market");
await p.waitForSelector(".mmain .tiles > .tile:has-text('400 tUSD')");
ok("vault: deposit 100 tUSD is ONE transaction: tUSD.approve(vault, 100), deposit(100, you); it goes to the liquidity market; your deposit 300 -> 400");
await shot(p, "vault2-desktop");
await desktopLayout(p, "vault2");
await compactLayouts(p, "vault2");

await p.click(".mcard [data-mode='withdraw']");
await p.locator(".mcard input").first().fill("50");
d = await oneTx(p, ".mcard .mbtn");
assert.equal(d[0].tx.name, "withdraw");
assert.deepEqual([d[0].tx.args[0], d[0].tx.args[1], d[0].tx.args[2]], [50n * E18, ME, ME]);
await p.click(".mcard [data-mode='redeem']");
await p.locator(".mcard input").first().fill("10");
await p.waitForSelector(".mcard .mprev:has-text('10 tUSD')");
d = await oneTx(p, ".mcard .mbtn");
assert.equal(d[0].tx.name, "redeem");
assert.equal(d[0].tx.args[0], 10n * E18);
await p.click(".mcard [data-mode='withdraw']");
await p.click(".mcard .mmax");
await p.waitForFunction(() => document.querySelector(".mcard input").value === "340");
d = await oneTx(p, ".mcard .mbtn");
assert.equal(d[0].tx.name, "redeem");
assert.equal(d[0].tx.args[0], 340n * E18);
assert.equal(vaultOf(V0).shares.get(lc(ME)), 0n);
ok("vault: withdraw 50 is withdraw(50, you, you); redeem 10 shares is redeem(10); withdraw Max is redeem(all 340 shares)");
await p.close();

// ---------------------------------------------------------------- curate: create and set up a vault

p = await open("/apps/morpho/#curate");
await p.waitForSelector(".estate:has-text('Connect a wallet to see the vaults')");
await connect(p);
await p.waitForSelector(".apanel:has-text('You hold no role on the 1 Vault V2 vault')");
await shot(p, "curate-desktop");
await desktopLayout(p, "curate");
await compactLayouts(p, "curate");
d = await oneTx(p, ".mcreate .mbtn");
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[V2F, "createVaultV2"]]);
assert.deepEqual([d[0].tx.args[0], d[0].tx.args[1]], [ME, TUSD]);
const V1 = VSLOTS[1];
await p.waitForFunction((a) => location.hash === `#curate/${a}`, lc(V1));
await p.waitForSelector("[data-step='1'] .mbtn");
ok("curate: Create vault is ONE transaction, VaultV2Factory.createVaultV2(you, tUSD, random salt); the page opens the new vault's setup");

const step = (k) => `[data-step='${k}']`;
assert.match(await p.locator(step(3)).innerText(), /Only the curator can submit this \(no curator yet\)/);
assert.ok(await p.locator(`${step(3)} .mbtn`).isDisabled());
ok("curate: step 3 is off until there is a curator, and says why");

await p.locator(`${step(1)} input`).nth(0).fill("My tUSD Vault V2");
await p.locator(`${step(1)} input`).nth(1).fill("mytUSD");
d = await oneTx(p, `${step(1)} .mbtn`);
assert.deepEqual(d.map((c) => [c.tx.name, c.tx.args[0]]), [["setName", "My tUSD Vault V2"], ["setSymbol", "mytUSD"]]);
await p.waitForSelector(`${step(2)} .mbtn:not([disabled])`);
d = await oneTx(p, `${step(2)} .mbtn`);
assert.deepEqual(d.map((c) => [c.tx.name, c.tx.args[0]]), [["setCurator", ME]]);
await p.waitForSelector(`${step(3)} .mbtn:has-text('Submit and execute')`);
d = await oneTx(p, `${step(3)} .mbtn`);
assert.deepEqual(d.map((c) => c.tx.name), ["submit", "setIsAllocator"]);
assert.equal(d[0].tx.args[0], V2I.encodeFunctionData("setIsAllocator", [ME, true]));
assert.deepEqual([...d[1].tx.args], [ME, true]);
await p.waitForSelector(`${step(3)} .pill.ok`);
ok("curate: name and symbol (setName + setSymbol), curator (setCurator(you)), allocator: submit(setIsAllocator(you, true)) and setIsAllocator in ONE transaction (timelock 0)");

d = await oneTx(p, `${step(4)} button:has-text('Create the market adapter')`);
assert.deepEqual(d.map((c) => [c.to, c.tx.name, c.tx.args[0]]), [[AF, "createMorphoMarketV1AdapterV2", V1]]);
const A1 = ASLOTS[1];
d = await oneTx(p, `${step(4)} button:has-text('Add the adapter')`);
assert.deepEqual(d.map((c) => c.tx.name), ["submit", "addAdapter"]);
assert.equal(d[1].tx.args[0], A1);
await p.waitForSelector(`${step(4)} .pill.ok`);
ok("curate: the market adapter: createMorphoMarketV1AdapterV2(vault), then submit(addAdapter) + addAdapter in one transaction");

// Lengthen the absolute-cap timelock to 24 h: caps then wait under Pending actions.
await p.locator(".apanel:has(h2:text-is('Timelocks')) select").selectOption("increaseAbsoluteCap");
await p.locator(".apanel:has(h2:text-is('Timelocks')) input").fill("24");
d = await oneTx(p, ".apanel:has(h2:text-is('Timelocks')) .mbtn");
assert.deepEqual(d.map((c) => c.tx.name), ["submit", "increaseTimelock"]);
assert.deepEqual([d[1].tx.args[0], d[1].tx.args[1]], [selectorOf("increaseAbsoluteCap"), DAY]);
await p.waitForSelector(".apanel:has(h2:text-is('Timelocks')) tr:has-text('Raise an absolute cap'):has-text('1 d')");
ok("curate: timelock of increaseAbsoluteCap set to 24 h: submit(increaseTimelock) + increaseTimelock in one transaction");

await p.locator(`${step(5)} .mamt`).fill("500000");
await p.waitForSelector(`${step(5)} .mbtn:has-text('Submit caps')`);
assert.match(await p.locator(`${step(5)} .mprev`).innerText(), /6 \(adapter, collateral and market ids\)/);
d = await oneTx(p, `${step(5)} .mbtn`);
const names = d.map((c) => c.tx.name);
assert.deepEqual(names, ["submit", "submit", "submit", "submit", "submit", "submit", "increaseRelativeCap", "increaseRelativeCap", "increaseRelativeCap"]);
const subs = d.slice(0, 6).map((c) => V2I.parseTransaction({ data: c.tx.args[0] }));
assert.deepEqual(subs.map((s) => s.name), ["increaseAbsoluteCap", "increaseRelativeCap", "increaseAbsoluteCap", "increaseRelativeCap", "increaseAbsoluteCap", "increaseRelativeCap"]);
assert.deepEqual(subs.filter((s) => s.name === "increaseAbsoluteCap").map((s) => s.args[0]), [idData.adapter(A1), idData.collateral(NSTRK), idData.market(A1, MP)]);
assert.ok(subs.every((s) => s.name === "increaseRelativeCap" ? s.args[1] === WAD : s.args[1] === 500000n * E18));
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')) tbody tr >> nth=2");
const pend = await p.locator(".apanel:has(h2:text-is('Pending actions'))").innerText();
assert.match(pend, /Raise the absolute cap of adapter/);
assert.match(pend, /Raise the absolute cap of collateral STRK to 500,000 tUSD/);
assert.match(pend, /in 1 d/);
assert.ok(await p.locator(".apanel:has(h2:text-is('Pending actions')) button:text-is('Execute')").first().isDisabled());
assert.match(await p.locator(".apanel:has(h2:text-is('Pending actions')) .why-off").first().innerText(), /Executable in 1 d/);
ok("curate: caps for STRK / tUSD: 6 submits (absolute and relative caps on the adapter, collateral and market ids) and the 3 relative caps executed at once; the 3 absolute caps wait 1 d under Pending actions, Execute off with the reason");
await shot(p, "curate-setup-desktop");
await desktopLayout(p, "curate setup");
await compactLayouts(p, "curate setup");

// A day later: execute each (anyone can).
W.now += DAY + 1n;
await p.reload();
await p.waitForSelector("#app-wallet button");
if (!(await p.locator("#app-wallet .dot.ok").count())) await connect(p);
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')) .pill.ok >> nth=2");
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')) button:text-is('Execute'):not([disabled])");
for (let i = 0; i < 3; i++) {
  d = await oneTx(p, ".apanel:has(h2:text-is('Pending actions')) button:text-is('Execute')");
  assert.equal(d[0].tx.name, "increaseAbsoluteCap");
}
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')):has-text('Nothing is waiting')");
await p.waitForSelector(`${step(5)} .pill.ok`);
ok("curate: after the timelock, Execute sends each change on its own (increaseAbsoluteCap x 3); step 5 is done");

// Deposit 200 into the new vault (no liquidity market yet: idle), then allocate.
await p.evaluate((a) => { location.hash = `#vault/${a}`; }, lc(V1));
await p.waitForSelector(".mcard [data-mode='deposit']");
assert.match(await p.locator(".mtitle").innerText(), /New deposits stay idle until an allocator allocates them/);
await p.locator(".mcard input").first().fill("200");
await p.waitForSelector(".mcard .mprev:has-text('held idle')");
d = await oneTx(p, ".mcard .mbtn");
assert.deepEqual(d.map((c) => c.tx.name), ["approve", "deposit"]);
assert.equal(bal(V1), 200n * E18);
await p.evaluate((a) => { location.hash = `#curate/${a}`; }, lc(V1));
await p.waitForSelector(`${step(6)} .mbtn`);
await p.locator(`${step(6)} .mamt`).fill("150");
await p.waitForSelector(`${step(6)} .mbtn:has-text('Allocate and set liquidity market')`);
d = await oneTx(p, `${step(6)} .mbtn`);
assert.deepEqual(d.map((c) => c.tx.name), ["allocate", "setLiquidityAdapterAndData"]);
assert.deepEqual([d[0].tx.args[0], d[0].tx.args[1], d[0].tx.args[2]], [A1, marketData(MP), 150n * E18]);
assert.equal(capOf(vaultOf(V1), capId(idData.market(A1, MP))).alloc, 150n * E18);
assert.equal(bal(V1), 50n * E18);
ok("curate: allocate 150 of 200 idle tUSD to STRK / tUSD and make it the liquidity market: ONE transaction, allocate + setLiquidityAdapterAndData");

// The allocation step refuses more than the caps and the idle balance allow.
await p.waitForSelector(`${step(6)} .pill.ok`);
await p.locator(`${step(6)} .mamt`).fill("60");
await p.waitForSelector(`${step(6)} .mwhy:has-text('The vault holds 50 tUSD idle')`);
assert.ok(await p.locator(`${step(6)} .mbtn`).isDisabled());
ok("curate: allocating 60 with 50 idle is refused in the page with the reason");

// Revoke: lengthen setIsAllocator's timelock, submit an allocator, revoke it.
await p.locator(".apanel:has(h2:text-is('Timelocks')) select").selectOption("setIsAllocator");
await p.locator(".apanel:has(h2:text-is('Timelocks')) input").fill("48");
await oneTx(p, ".apanel:has(h2:text-is('Timelocks')) .mbtn");
await p.locator(`${step(3)} input`).fill(OTHER2);
await p.waitForSelector(`${step(3)} .mbtn:text-is('Submit')`);
d = await oneTx(p, `${step(3)} .mbtn`);
assert.deepEqual(d.map((c) => c.tx.name), ["submit"]);
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')) tr:has-text('Add allocator')");
await p.locator(".apanel:has(h2:text-is('Pending actions')) button:text-is('Revoke')").click();
await p.waitForSelector("dialog.hdconfirm[open]");
const k = chain.sent.length, before = await vlist(p);
await p.click("dialog.hdconfirm button:text-is('Revoke')");
await p.waitForFunction((n) => document.querySelectorAll(".txlist .pill.ok").length > n, before, { timeout: 20000 });
assert.equal(chain.sent.length, k + 1);
assert.equal(evmCallsOf(chain, chain.sent.at(-1)).map((c) => V2I.parseTransaction({ data: c.data }).name)[0], "revoke");
await p.waitForSelector(".apanel:has(h2:text-is('Pending actions')):has-text('Nothing is waiting')");
ok("curate: with a 2 d timelock on setIsAllocator, adding an allocator only submits; Revoke asks to confirm, then sends revoke(data) and the action is gone");
await p.close();

// Someone else's vault: every step says who may act.
p = await open(`/apps/morpho/#curate/${lc(V0)}`);
await connect(p);
await p.waitForSelector(`${step(1)} .mwhy:has-text('Only the owner can do this')`);
assert.match(await p.locator(`${step(5)}`).innerText(), /Only the curator can submit this \(curator: 0x/);
assert.match(await p.locator(`${step(6)}`).innerText(), /Only an allocator can do this/);
assert.match(await p.locator(".mhrow").innerText(), /you: no role/);
ok("curate: on another account's vault the steps are off and name the owner, curator or allocator role needed");
await p.close();

// ---------------------------------------------------------------- Earn and Dashboard with both vaults

p = await open("/apps/morpho/#dashboard");
await connect(p);
await p.waitForSelector(".apanel:has(h2:text-is('Vault deposits')) tr:has-text('My tUSD Vault V2')");
assert.match(await p.locator(".apanel:has(h2:text-is('Vault deposits'))").innerText(), /200 tUSD/);
ok("dashboard: the Vault V2 deposit (200 tUSD in My tUSD Vault V2)");
await p.click(".mnav a[data-tab='earn']");
await p.waitForSelector(".mtable tbody tr:has(.mv2):has-text('My tUSD Vault V2')");
assert.equal(await p.locator(".mtable tbody tr:has(.mv2)").count(), 2);
ok("earn: both Vault V2 vaults listed");
await p.close();

// ---------------------------------------------------------------- accessibility: light and dark, desktop and phone

for (const theme of ["light", "dark"]) {
  for (const width of [1440, 390]) {
    for (const [path, wait] of [["/apps/morpho/#earn", ".mtable tbody tr"], [`/apps/morpho/#vault/${lc(V0)}`, ".mcard"], ["/apps/morpho/#curate", ".mcreate"], [`/apps/morpho/#curate/${lc(V1)}`, "[data-step='6']"]]) {
      const q = await open(path, { width, theme });
      await connect(q);
      await q.waitForSelector(wait);
      await q.waitForTimeout(300);
      await axeCheck(q, `${theme} ${width} ${path}`);
      if (shots && theme === "light" && width === 390) await shot(q, `${path.split("#")[1].split("/")[0]}${path.includes("/0x") ? "-page" : ""}-mobile`);
      await q.close();
    }
  }
}
ok("axe-core: Earn, the Vault V2 page, Curate and the setup page: no WCAG A/AA violations in light and dark at 1440 and 390 px");

// ---------------------------------------------------------------- not deployed

site.close();
const out2 = join(tmp, "site2");
const site2 = await serveSite({ data: dataDir, state: stateDir("state2", false), out: out2 });
p = await openPage(browser, site2.base, chain, "/apps/morpho/#earn", { account: ACCOUNT, errors });
await p.waitForSelector(".mview p:has-text('VaultV2Factory is not deployed on this network')");
assert.doesNotMatch(await p.locator(".mnav").innerText(), /Curate/);
await p.evaluate(() => { location.hash = "#curate"; });
await p.waitForSelector(".estate:has-text('VaultV2Factory is not deployed on this network yet')");
ok("not deployed: without VaultV2Factory Earn says so, there is no Curate tab, and #curate says vaults cannot be created here");
await p.close();
site2.close();

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
