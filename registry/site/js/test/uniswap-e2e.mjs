// Browser test of the Uniswap v4 app (/apps/uniswap/) against the mock chain:
// swap (exact input and output, one and two pools, native STRK and ERC20
// input), Explore (pool stats from Swap and ModifyLiquidity logs, 24 h window
// from block timestamps), the pool page, positions (status, fees owed,
// collect, remove, add) and new positions (existing pool, new pool). Every
// wallet transaction the page sends is decoded and checked. Cartridge
// Controller: connect, swaps (a value call, a 3-call batch), register_account
// and the silent reconnect through the real SDK and a stand-in keychain.
//
//   node test/uniswap-e2e.mjs [--shots DIR]
//
// Self-contained: builds the site from sample-data plus a registry state file
// written here, so it needs no deployment and no network.

import { chromium } from "playwright-core";
import { snap, compactLayouts } from "./layout.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, getBytes, MaxUint256, toBeHex } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import { buildSync } from "esbuild";
import * as F from "../src/felt.js";
import * as V4 from "../src/apps/v4.js";

const args = process.argv.slice(2);
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
if (shots) mkdirSync(shots, { recursive: true });
const SITE = new URL("../../", import.meta.url).pathname;
const SAMPLE = join(SITE, "sample-data");
const tmp = mkdtempSync(join(tmpdir(), "hd-uni-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

// ---------------------------------------------------------------- the chain

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = "0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0");
const HEAD = 19400000;
// Block times are relative to the start of the run: a slow machine can age "1 min ago" to "2 min ago" by the activity checks.
const NOW = Math.floor(Date.now() / 1000);
const E18 = 10n ** 18n;
const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;
// Blocks 2 s apart, the head now: the last 24 h start 43,200 blocks back.
const answer = chain.answer.bind(chain);
chain.answer = (method, params) => {
  if (method === "starknet_getBlockWithTxHashes") {
    const id = params[0];
    const num = id && typeof id === "object" && id.block_number !== undefined ? Number(id.block_number) : HEAD;
    return { block_number: num, block_hash: "0xb10c", parent_hash: "0x1", timestamp: NOW - (HEAD - num) * 2, transactions: [], l2_gas_price: { price_in_fri: "0x1" } };
  }
  return answer(method, params);
};

const addr = (k) => "0x" + k.toString(16).padStart(40, "0");
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const TUSD = addr(0x1001n), PM = addr(0x2000n), P2 = addr(0x2005n), ROUTER = addr(0x2001n), POSM = addr(0x2002n), SVIEW = addr(0x2003n), QUOTER = addr(0x2004n), FAUCET = addr(0x3001n);
const native = Object.fromEntries(readFileSync(join(SITE, "..", "native", "sepolia.toml"), "utf8").split("\n")
  .map((l) => l.match(/^(\w+) = \{ evm = "(0x[0-9a-fA-F]{40})", native = "(0x[0-9a-fA-F]+)"/)).filter(Boolean).map((m) => [m[1], { evm: m[2], sn: BigInt(m[3]) }]));
assert.ok(native.STRK && native.ETH && native.USDC, "registry/native/sepolia.toml links STRK, ETH and USDC");
const ETHL = native.ETH.evm;

// Site data: sample-data with the mock network; registry state with every deployment.
const data = join(tmp, "data");
mkdirSync(join(data, "contracts"), { recursive: true });
const index = JSON.parse(readFileSync(join(SAMPLE, "index.json")));
const net = index.network;
index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true, value_token: F.hex(native.STRK.sn) } };
writeFileSync(join(data, "index.json"), JSON.stringify(index));
for (const f of readdirSync(join(SAMPLE, "contracts"))) copyFileSync(join(SAMPLE, "contracts", f), join(data, "contracts", f));
const stateDir = join(tmp, "state");
mkdirSync(stateDir);
const st = (a) => ({ address: sn(BigInt(a)), evm_address: a, deploy_block: HEAD - 100000 });
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "uniswap-v4-pool-manager": st(PM), "uniswap-permit2": st(P2), "uniswap-universal-router-v2": st(ROUTER), "uniswap-v4-position-manager": st(POSM),
  "uniswap-v4-state-view": st(SVIEW), "uniswap-v4-quoter": st(QUOTER), "test-usd": st(TUSD), "faucet-tusd": st(FAUCET),
  // Seaport deployed: position pages link their marketplace card.
  "seaport-1-6": st("0x0000000000000000000000000000000000005ea9"),
} }));

// Tokens: tUSD (a hyperdrive contract) and the native links (STRK, ETH, USDC).
const allowances = new Map();
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function totalSupply() view returns (uint256)", "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)"];
chain.contract(sn(BigInt(TUSD)), TUSD, handler(ERC20, {
  symbol: () => ["tUSD"], name: () => ["hyperdrive Test USD"], decimals: () => [18], balanceOf: () => [5000n * E18], totalSupply: () => [10n ** 9n * E18], allowance: () => [0n],
}, chain));
const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));
for (const [sym, dec, bal] of [["STRK", 18n, 1000n * E18], ["ETH", 18n, 2n * E18], ["USDC", 6n, 0n]]) {
  chain.native(native[sym].sn, native[sym].evm, {
    symbol: () => [shortStr(sym)], name: () => [shortStr(sym === "STRK" ? "Starknet Token" : sym === "ETH" ? "Ether" : "USD Coin")], decimals: () => [dec],
    balance_of: () => [bal, 0n], balanceOf: () => [bal, 0n], allowance: () => [0n, 0n], total_supply: () => [10n ** 9n * E18, 0n],
  });
}

// Pools: native STRK / tUSD at 0.25 (0.30%), tUSD / ETH at 0.0005 (0.05%).
const key1 = { currency0: V4.ZERO, currency1: TUSD, fee: 3000, tickSpacing: 60, hooks: V4.ZERO };
const key2 = { currency0: TUSD, currency1: ETHL, fee: 500, tickSpacing: 10, hooks: V4.ZERO };
const id1 = V4.poolId(key1), id2 = V4.poolId(key2);
const sq1 = V4.sqrtPriceFromPrice("0.25", 18, 18), sq2 = V4.sqrtPriceFromPrice("0.0005", 18, 18);
const sqrtOf = { [id1]: sq1, [id2]: sq2 };
const keyId = (k) => V4.poolId({ currency0: k[0], currency1: k[1], fee: Number(k[2]), tickSpacing: Number(k[3]), hooks: k[4] });
const tick1 = V4.tickAtSqrtPrice(sq1);
const pad = (a) => "0x" + a.slice(2).toLowerCase().padStart(64, "0");
const T = (sig) => keccak256(Buffer.from(sig));
chain.contract(sn(BigInt(PM)), PM, handler(["function owner() view returns (address)"], {}, chain));
const init = (id, k, sq, block) => chain.log(sn(BigInt(PM)), [T("Initialize(bytes32,address,address,uint24,int24,address,uint160,int24)"), id, pad(k.currency0), pad(k.currency1)],
  coder.encode(["uint24", "int24", "address", "uint160", "int24"], [k.fee, k.tickSpacing, k.hooks, sq, V4.tickAtSqrtPrice(sq)]), block);
const modify = (id, tl, tu, L, block) => chain.log(sn(BigInt(PM)), [T("ModifyLiquidity(bytes32,address,int24,int24,int256,bytes32)"), id, pad(POSM)],
  coder.encode(["int24", "int24", "int256", "bytes32"], [tl, tu, L, "0x" + "00".repeat(32)]), block);
const swapLog = (id, a0, a1, sq, block) => chain.log(sn(BigInt(PM)), [T("Swap(bytes32,address,int128,int128,uint160,uint128,int24,uint24)"), id, pad(ROUTER)],
  coder.encode(["int128", "int128", "uint160", "uint128", "int24", "uint24"], [a0, a1, sq, 10n ** 21n, V4.tickAtSqrtPrice(sq), 3000]), block);
init(id1, key1, sq1, HEAD - 90000);
init(id2, key2, sq2, HEAD - 80000);
modify(id1, V4.minUsableTick(60), V4.maxUsableTick(60), 10n ** 21n, HEAD - 85000);
modify(id2, V4.minUsableTick(10), V4.maxUsableTick(10), 10n ** 21n, HEAD - 79000);
swapLog(id1, -5n * E18, 1245n * 10n ** 15n, (sq1 * 995n) / 1000n, HEAD - 60000); // older than 24 h
swapLog(id1, -10n * E18, 2490n * 10n ** 15n, (sq1 * 990n) / 1000n, HEAD - 100);
swapLog(id1, 3980n * 10n ** 15n, -1n * E18, sq1, HEAD - 50);

const Q128 = 1n << 128n;
chain.contract(sn(BigInt(SVIEW)), SVIEW, handler([
  "function getSlot0(bytes32) view returns (uint160,int24,uint24,uint24)", "function getLiquidity(bytes32) view returns (uint128)",
  "function getPositionInfo(bytes32,address,int24,int24,bytes32) view returns (uint128,uint256,uint256)", "function getFeeGrowthInside(bytes32,int24,int24) view returns (uint256,uint256)"], {
  getSlot0: ([id]) => [sqrtOf[id], V4.tickAtSqrtPrice(sqrtOf[id]), 0, id === id1 ? 3000 : 500],
  getLiquidity: () => [10n ** 21n],
  getPositionInfo: () => [10n ** 20n, 0n, 0n],
  // With L 1e20: 1 STRK and 0.5 tUSD owed.
  getFeeGrowthInside: () => [(Q128 + 99n) / 100n, (Q128 + 199n) / 200n],
}, chain));
// The quoter: the pool's price less its fee, hop by hop.
const hopOut = (sq, z, fee, amt) => (z ? (amt * sq * sq) >> 192n : (amt << 192n) / (sq * sq)) * BigInt(1000000 - fee) / 1000000n;
const hopIn = (sq, z, fee, out) => ((z ? (out << 192n) / (sq * sq) : (out * sq * sq) >> 192n) * 1000000n) / BigInt(1000000 - fee) + 1n;
const pkKey = (from, pk) => { const [c0, c1] = V4.sortCurrencies(from, pk[0]); return { currency0: c0, currency1: c1, fee: Number(pk[1]), tickSpacing: Number(pk[2]), hooks: pk[3] }; };
const quotes = [];
chain.contract(sn(BigInt(QUOTER)), QUOTER, handler([
  "function quoteExactInputSingle(((address,address,uint24,int24,address),bool,uint128,bytes)) returns (uint256,uint256)",
  "function quoteExactOutputSingle(((address,address,uint24,int24,address),bool,uint128,bytes)) returns (uint256,uint256)",
  "function quoteExactInput((address,(address,uint24,int24,address,bytes)[],uint128)) returns (uint256,uint256)",
  "function quoteExactOutput((address,(address,uint24,int24,address,bytes)[],uint128)) returns (uint256,uint256)"], {
  quoteExactInputSingle: ([p]) => { quotes.push("in1"); return [hopOut(sqrtOf[keyId(p[0])], p[1], Number(p[0][2]), p[2]), 0n]; },
  quoteExactOutputSingle: ([p]) => { quotes.push("out1"); return [hopIn(sqrtOf[keyId(p[0])], p[1], Number(p[0][2]), p[2]), 0n]; },
  quoteExactInput: ([p]) => {
    quotes.push("in2");
    let c = p[0], a = p[2];
    for (const pk of p[1]) { const k = pkKey(c, pk); a = hopOut(sqrtOf[V4.poolId(k)], k.currency0.toLowerCase() === c.toLowerCase(), k.fee, a); c = pk[0]; }
    return [a, 0n];
  },
  quoteExactOutput: ([p]) => {
    quotes.push("out2");
    let c = p[0], a = p[2];
    for (const pk of [...p[1]].reverse()) { const k = pkKey(c, pk); a = hopIn(sqrtOf[V4.poolId(k)], k.currency0.toLowerCase() === pk[0].toLowerCase(), k.fee, a); c = pk[0]; }
    return [a, 0n];
  },
}, chain));
chain.contract(sn(BigInt(ROUTER)), ROUTER, handler(["function execute(bytes,bytes[],uint256) payable"], {}, chain));
chain.contract(sn(BigInt(P2)), P2, handler(["function allowance(address,address,address) view returns (uint160,uint48,uint48)"], { allowance: () => [0n, 0n, 0n] }, chain));
// Positions: #7 in range and #8 above the price (only STRK), both the account's; #9 was sent away.
const info = (pid, tl, tu) => (BigInt(pid) & ~((1n << 56n) - 1n)) | (BigInt.asUintN(24, BigInt(tu)) << 32n) | (BigInt.asUintN(24, BigInt(tl)) << 8n);
const POS = { 7n: [-16080, -11760], 8n: [0, 600], 9n: [-600, 600] };
chain.contract(sn(BigInt(POSM)), POSM, handler(["function ownerOf(uint256) view returns (address)", "function getPoolAndPositionInfo(uint256) view returns ((address,address,uint24,int24,address),uint256)",
  "function getPositionLiquidity(uint256) view returns (uint128)"], {
  ownerOf: ([id]) => [id === 9n ? addr(0xdeadn) : ME],
  getPoolAndPositionInfo: ([id]) => [[key1.currency0, key1.currency1, 3000, 60, V4.ZERO], info(id1, ...POS[id])],
  getPositionLiquidity: () => [10n ** 20n],
}, chain));
for (const id of [7n, 8n, 9n]) chain.log(sn(BigInt(POSM)), [T("Transfer(address,address,uint256)"), "0x" + "00".repeat(32), pad(ME), toBeHex(id, 32)], "0x", HEAD - 30);
chain.contract(sn(BigInt(FAUCET)), FAUCET, handler(["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)", "function cooldown(address) view returns (uint256)", "function claim()"],
  { token: () => [TUSD], amount: () => [1000n * E18], period: () => [86400n], cooldown: () => [0n] }, chain));

// ---------------------------------------------------------------- the site

const out = join(tmp, "site");
execFileSync("python3", [join(SITE, "build.py"), "--data", data, "--out", out, "--state", stateDir], { stdio: ["ignore", "ignore", "inherit"] });
const cfg = JSON.parse(readFileSync(join(out, "apps", "uniswap", "index.html"), "utf8").match(/<script type="application\/json" id="hd-app">(.*?)<\/script>/s)[1]);
assert.deepEqual(cfg.uniswap.tokens.map((t) => t.slug || t.native_link), ["test-usd", "STRK", "ETH", "USDC"]);
assert.equal(cfg.faucets[0].evm.toLowerCase(), FAUCET);
ok("build: the Uniswap page config lists tUSD and the native links (registry/native/sepolia.toml) and the tUSD faucet");

const TYPES = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".json": "application/json", ".png": "image/png", ".webp": "image/webp", ".svg": "image/svg+xml" };
const srv = createServer((req, res) => {
  let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
  if (p.endsWith("/")) p += "index.html";
  const f = join(out, p);
  if (!f.startsWith(out) || !existsSync(f)) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": TYPES[extname(f)] || "application/octet-stream" });
  res.end(readFileSync(f));
});
await new Promise((r) => srv.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${srv.address().port}`;

const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
async function open(hash, width = 1440) {
  const page = await browser.newPage({ viewport: { width, height: width < 600 ? 844 : 900 } });
  page.on("pageerror", (e) => errors.push(`${hash}: ${e.message}`));
  page.on("console", (m) => { if (m.type() === "error") errors.push(`${hash}: ${m.text()}`); if (process.env.HD_DEBUG) console.error("console", m.text()); });
  await page.route("http://mock.rpc/**", async (route) => {
    const body = JSON.parse(route.request().postData());
    const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
    await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
  });
  await page.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
  await page.addInitScript((account) => {
    window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: account, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
  }, ACCOUNT);
  await page.goto(`${base}/apps/uniswap/${hash}`);
  return page;
}
async function connect(page) {
  await page.click("#app-wallet button:has-text('Connect wallet')");
  await page.click("#app-wallet .wbtn.dev");
  await page.waitForSelector("#app-wallet .dot.ok");
}
const shot = async (page, name) => { if (shots) await snap(page, shots, name); };

const all = new Interface(["function approve(address,uint256) returns (bool)", "function approve(address,address,uint160,uint48)", "function execute(bytes,bytes[],uint256) payable",
  "function modifyLiquidities(bytes,uint256) payable", "function initializePool((address,address,uint24,int24,address),uint160) payable returns (int24)"]);
const aliasOf = (c) => [...chain.byAlias].find(([, s]) => s === BigInt(c.contract_address))?.[0];
/// A sent Starknet call as { to, entry, tx (parsed EVM call), value }.
function dec(c) {
  if (c.entry_point !== "__evm_call" && c.entry_point !== "__evm_call_value") return { to: aliasOf(c), entry: c.entry_point, calldata: c.calldata.map(BigInt) };
  const f = c.calldata.map(BigInt);
  const len = Number(f[0]);
  const d = "0x" + Buffer.from(F.decodeBytes(f.slice(1, 1 + len))).toString("hex");
  const value = c.entry_point === "__evm_call_value" ? f.at(-2) + (f.at(-1) << 128n) : 0n;
  return { to: aliasOf(c), entry: c.entry_point, tx: all.parseTransaction({ data: d }), value };
}
const actsOf = (unlockData) => [...getBytes(coder.decode(["bytes", "bytes[]"], unlockData)[0])];
/// Click `button` and wait for exactly one wallet transaction that the page shows confirmed.
async function oneTx(page, click) {
  const before = chain.sent.length;
  const done = await page.locator(".txlist .tx").count();
  await click();
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .tx").length > k, done, { timeout: 20000 });
  assert.equal(chain.sent.length, before + 1, "exactly one wallet transaction");
  assert.match(await page.locator(".txlist .tx").first().innerText(), /Succeeded in block/);
  return chain.sent.at(-1).map(dec);
}
const cta = (page) => page.locator(".uni-card .uni-cta");
async function ctaText(page, re) {
  await page.waitForFunction((src) => new RegExp(src).test(document.querySelector(".uni-card .uni-cta")?.textContent || ""), re.source, { timeout: 15000 });
}

// ---------------------------------------------------------------- swap

let p = await open("");
await page_ready(p);
async function page_ready(page) { await page.waitForSelector(".uni-card .uni-tok:not(.empty)"); }
assert.match(await p.locator(".uni-box").first().innerText(), /STRK/);
assert.match(await p.locator(".uni-box").nth(1).innerText(), /tUSD/);
ok("swap: the card opens on native STRK -> tUSD; tabs Swap, Explore, Positions");
await p.fill("[data-role=sell]", "10");
await ctaText(p, /Connect wallet/);
assert.equal(await p.inputValue("[data-role=buy]"), "2.4925");
ok("swap: quote before connecting: 10 STRK -> 2.4925 tUSD (V4Quoter), button asks to connect");
await connect(p);
await ctaText(p, /^Review swap$/);
const q = await p.locator(".uni-quote").innerText();
assert.match(q, /1 STRK = 0\.24925 tUSD/);
await p.click(".uni-quote summary");
assert.equal(await p.locator(".uni-quote dd[data-k=min]").innerText(), "2.48 tUSD");
assert.equal(await p.locator(".uni-quote dd[data-k=impact]").innerText(), "0.00%");
assert.equal(await p.locator(".uni-quote dd[data-k=route]").innerText(), "STRK > tUSD");
assert.match(await p.locator(".uni-box").first().innerText(), /Balance: 1,000 STRK/);
ok("swap: rate, price impact 0.00% (quote = pool price less fee), minimum received 2.48 tUSD at 0.5% slippage, route, balance 1,000 STRK");
await shot(p, "swap-desktop");
await compactLayouts(p, "swap-desktop");
await cta(p).click();
await p.waitForSelector("dialog.uni-dlg >> text=Confirm swap");
assert.equal(await p.locator("dialog.uni-dlg ol.calls li").count(), 1);
await shot(p, "swap-review");
await compactLayouts(p, "swap-review");
let sent = await oneTx(p, () => p.click("dialog.uni-dlg button:has-text('Confirm swap')"));
assert.equal(sent.length, 2);
assert.equal(sent[0].entry, "approve");
assert.equal(sent[0].to, BigInt(native.STRK.evm));
assert.equal(sent[1].to, BigInt(ROUTER));
assert.equal(sent[1].entry, "__evm_call_value");
assert.equal(sent[1].value, 10n * E18);
assert.equal(sent[1].tx.name, "execute");
assert.equal(sent[1].tx.args[0], "0x10");
assert.deepEqual(actsOf(sent[1].tx.args[1][0]), [0x06, 0x0c, 0x0f]);
const [, sp] = coder.decode(["bytes", "bytes[]"], sent[1].tx.args[1][0]);
const [single] = coder.decode([`tuple(tuple(address,address,uint24,int24,address),bool,uint128,uint128,bytes)`], sp[0]);
assert.equal(single[2], 10n * E18);
assert.equal(single[3], (2492500000000000000n * 9950n) / 10000n);
ok("swap: native STRK in is ONE transaction: value 10 STRK to UniversalRouter.execute(V4_SWAP: SWAP_EXACT_IN_SINGLE, SETTLE_ALL, TAKE_ALL), minimum out 0.5% under the quote; no approvals");

// Two pools, exact output: STRK -> ETH via tUSD; type in the buy box.
await p.click(".uni-box >> nth=1 >> .uni-tok");
await p.waitForSelector(`dialog.uni-dlg .uni-item[data-addr="${ETHL}"]`);
assert.ok(await p.locator("dialog.uni-dlg .uni-item").count() >= 5);
await p.click(`dialog.uni-dlg .uni-item[data-addr="${ETHL}"]`);
await p.fill("[data-role=buy]", "0.001");
await ctaText(p, /^Review swap$/);
assert.equal(await p.locator(".uni-quote dd[data-k=route]").innerText(), "STRK > tUSD > ETH");
assert.match(await p.locator(".uni-quote").innerText(), /Maximum sent/);
const maxIn = await p.inputValue("[data-role=sell]");
assert.ok(Number(maxIn) > 8 && Number(maxIn) < 8.1, maxIn);
await cta(p).click();
sent = await oneTx(p, () => p.click("dialog.uni-dlg button:has-text('Confirm swap')"));
const ex = sent.at(-1);
assert.equal(ex.tx.args[0], "0x1004");
assert.deepEqual(actsOf(ex.tx.args[1][0]), [0x09, 0x0c, 0x0f]);
assert.deepEqual(coder.decode(["address", "address", "uint256"], ex.tx.args[1][1]).toArray(), [V4.ZERO, V4.MSG_SENDER, 0n]);
const [, op] = coder.decode(["bytes", "bytes[]"], ex.tx.args[1][0]);
const [eo] = coder.decode(["tuple(address,tuple(address,uint24,int24,address,bytes)[],uint128,uint128)"], op[0]);
assert.equal(eo[0], ETHL);
assert.deepEqual(eo[1].map((k) => k[0]), [V4.ZERO, TUSD]);
assert.equal(eo[2], 10n ** 15n);
assert.equal(ex.value, eo[3]);
ok("swap: exact output over two pools (STRK > tUSD > ETH): SWAP_EXACT_OUT with the path, value = maximum in (quote + 0.5%), then SWEEP of unused STRK to the sender");

// ERC20 in: tUSD -> STRK, exact input; approvals first. Then too much: insufficient balance and the faucet link.
await p.click(".uni-box >> nth=0 >> .uni-tok");
await p.click(`dialog.uni-dlg .uni-item[data-addr="${TUSD}"]`);
await p.click(".uni-box >> nth=1 >> .uni-tok");
await p.click(`dialog.uni-dlg .uni-item[data-addr="${V4.ZERO}"]`);
await p.fill("[data-role=sell]", "100");
await ctaText(p, /^Review swap$/);
await cta(p).click();
await p.waitForSelector("dialog.uni-dlg >> text=Confirm swap");
assert.deepEqual((await p.locator("dialog.uni-dlg ol.calls li").allTextContents()).map((t) => t.replace(/\(.*/, "")), ["tUSD.approve", "Permit2.approve", "UniversalRouter.execute"]);
sent = await oneTx(p, () => p.click("dialog.uni-dlg button:has-text('Confirm swap')"));
assert.deepEqual(sent.map((c) => [c.to, c.tx.signature]), [[BigInt(TUSD), "approve(address,uint256)"], [BigInt(P2), "approve(address,address,uint160,uint48)"], [BigInt(ROUTER), "execute(bytes,bytes[],uint256)"]]);
assert.equal(sent[0].tx.args[1], MaxUint256);
assert.equal(sent[1].tx.args[1].toLowerCase(), ROUTER);
assert.equal(sent[1].tx.args[2], 100n * E18);
assert.equal(sent[2].value, 0n);
ok("swap: tUSD in is ONE transaction: tUSD.approve(Permit2, max), Permit2.approve(tUSD, router, 100), execute(V4_SWAP)");
await p.fill("[data-role=sell]", "6000");
await ctaText(p, /Insufficient tUSD balance/);
assert.ok(await cta(p).isDisabled());
assert.match(await p.locator(".uni-hint").innerText(), /Get test tUSD/);
assert.equal(await p.locator("#faucet button:has-text('Get test tUSD')").count(), 1);
ok("swap: 6,000 tUSD with 5,000 held: 'Insufficient tUSD balance', and 'Get test tUSD' points at the faucet");
await p.close();

p = await open("#/swap?in=" + native.USDC.evm + "&out=" + TUSD, 390);
await page_ready(p);
await p.fill("[data-role=sell]", "1");
await ctaText(p, /No pool for this pair/);
assert.match(await p.locator(".uni-hint").innerText(), /Create a pool/);
ok("swap: USDC -> tUSD has no pool: 'No pool for this pair' with a link to create one");
await p.fill("[data-role=sell]", "");
await shot(p, "swap-mobile");
await compactLayouts(p, "swap-mobile");
await p.close();

// ---------------------------------------------------------------- explore

p = await open("#/explore");
await p.waitForSelector(`tr[data-pool="${id1}"] [data-k=vol]`);
const r1 = await p.locator(`tr[data-pool="${id1}"]`).innerText();
assert.match(r1, /STRK \/ tUSD/);
assert.match(r1, /0\.30%/);
assert.match(r1, /0\.25 tUSD/);
assert.match(r1, /1 STRK = 0\.25 tUSD/);
assert.match(r1, /3\.49 tUSD/); // volume 24 h in one unit: the tUSD legs, 2.49 + 1
assert.match(r1, /0\.0105 tUSD/); // fees 24 h: 0.03 STRK at the swap rate (0.00747) + 0.003 tUSD
const stats = await p.locator(".uni-stats").innerText();
assert.match(stats, /Pools\s+2/);
assert.match(stats, /Swaps, last 24 h\s+2/);
assert.match(stats, /Swaps, all time\s+3/);
// Pooled: full range L 1e21 at sqrt price 0.5: 2,000 STRK and 500 tUSD (rounded down).
assert.match(r1, /1,000 tUSD/); // TVL: 2,000 STRK at 0.25 + 500 tUSD
assert.match(await p.locator(`tr[data-pool="${id1}"] td[data-label=TVL]`).getAttribute("title"), /1,999\.99|2,000 STRK/);
ok("explore: pools with fee tier, price, TVL 1,000 tUSD from ModifyLiquidity, 24 h volume 3.49 tUSD and fees 0.0105 tUSD in one unit from Swap logs (the 3rd swap is older than 24 h by block time)");
await shot(p, "explore-desktop");
await compactLayouts(p, "explore-desktop");
await p.click(".uni-subtabs a:has-text('Transactions')");
await p.waitForSelector(".uni-table tbody tr td:has-text('Swap')");
assert.equal(await p.locator(".uni-table tbody tr").count(), 5);
assert.match(await p.locator(".uni-table tbody tr").first().innerText(), /[12] min ago\s+Swap tUSD\s+STRK \/ tUSD 0\.30%\s+1 tUSD\s+1 tUSD\s+for\s+3\.98 STRK/);
const adds = await p.locator(".uni-table tbody tr:has-text('Add')").allInnerTexts();
assert.equal(adds.length, 2);
for (const t of adds) assert.doesNotMatch(t, /1,000,000,000/, "no raw liquidity units in the table");
assert.ok(adds.some((t) => /(1,999\.99|2,000) STRK\s+and\s+(499\.9999|500) tUSD/.test(t)), adds.join(" | "));
ok("explore: transactions: 3 swaps and 2 liquidity adds, newest first, value in tUSD, adds as token amounts (no raw liquidity), explorer links");
await p.close();
p = await open("#/explore", 390);
await p.waitForSelector(`tr[data-pool="${id1}"]`);
await shot(p, "explore-mobile");
await compactLayouts(p, "explore-mobile");
await p.close();

p = await open(`#/pool/${id1}`);
await p.waitForSelector(".uni-chart svg path.ln");
assert.match(await p.locator(".uni-head").innerText(), /STRK \/ tUSD/);
const ps = await p.locator(".uni-stats").innerText();
assert.match(ps, /Volume, 24 h\s+3\.49 tUSD\s+2 swaps/);
assert.match(ps, /TVL\s+1,000 tUSD/);
assert.doesNotMatch(ps, /e21|tick/);
assert.match(await p.locator(".uni-grid > div:nth-child(2) details.uni-raw").textContent(), /Active liquidity\s*1\.00e21/);
assert.equal(await p.locator(".uni-chart details tbody tr").count(), 4);
assert.equal(await p.locator("section.uni-sec tbody tr").count(), 4);
ok("pool page: price chart (initial price and 3 swaps), stats, 4 transactions of this pool");
await shot(p, "pool-desktop");
await compactLayouts(p, "pool-desktop");
await p.close();

// ---------------------------------------------------------------- positions

p = await open("#/positions");
await p.waitForSelector("text=Connect a wallet to see your positions");
await connect(p);
await p.waitForSelector(".uni-pos[data-pos='7']");
assert.equal(await p.locator(".uni-pos").count(), 2);
assert.match(await p.locator(".uni-pos[data-pos='7']").innerText(), /In range/);
assert.match(await p.locator(".uni-pos[data-pos='8']").innerText(), /Out of range/);
assert.match(await p.locator(".uni-pos[data-pos='7']").innerText(), /1 STRK\s+0\.5 tUSD/);
await p.click(".uni-seg button:has-text('Out of range')");
assert.equal(await p.locator(".uni-pos").count(), 1);
ok("positions: #7 in range and #8 out of range from Transfer logs (#9 sent away is left out), fees owed 1 STRK + 0.5 tUSD, status filter");
await shot(p, "positions-desktop");
await compactLayouts(p, "positions-desktop");
await p.click(".uni-seg button:has-text('All')");
await p.click(".uni-pos[data-pos='7']");
await p.waitForSelector("button:has-text('Collect fees')");
assert.equal(await p.locator("dd[data-k=fees0]").innerText(), "1");
assert.match(await p.locator("a:text-is('Sell on Seaport')").getAttribute("href"), /^\/apps\/seaport\/#\/item\/0x[0-9a-fA-F]{40}\/7$/);
ok("position #7: links its Seaport card (Sell on Seaport)");
await shot(p, "position-desktop");
await compactLayouts(p, "position-desktop");
sent = await oneTx(p, async () => { await p.click("button:has-text('Collect fees')"); });
assert.equal(sent.length, 1);
assert.equal(sent[0].to, BigInt(POSM));
assert.deepEqual(actsOf(sent[0].tx.args[0]), [0x01, 0x11]);
let [, pp] = coder.decode(["bytes", "bytes[]"], sent[0].tx.args[0]);
assert.deepEqual(coder.decode(["uint256", "uint256", "uint128", "uint128", "bytes"], pp[0]).toArray().slice(0, 2), [7n, 0n]);
assert.equal(coder.decode(["address", "address", "address"], pp[1])[2].toLowerCase(), ME);
ok("position #7: Collect fees is one call, modifyLiquidities(DECREASE_LIQUIDITY 0, TAKE_PAIR to you)");

await p.waitForSelector(".uni-seg button:has-text('Remove liquidity')");
await p.click(".uni-seg button:has-text('Remove liquidity')");
await p.click(".uni-pct button:has-text('50%')");
await p.click(".uni-panel .uni-cta:has-text('Remove')");
await p.waitForSelector("dialog.uni-dlg");
sent = await oneTx(p, () => p.click("dialog.uni-dlg .uni-cta"));
[, pp] = coder.decode(["bytes", "bytes[]"], sent[0].tx.args[0]);
const decd = coder.decode(["uint256", "uint256", "uint128", "uint128", "bytes"], pp[0]).toArray();
assert.equal(decd[1], 5n * 10n ** 19n);
assert.ok(decd[2] > 0n && decd[3] > 0n);
ok("position #7: remove 50% is DECREASE_LIQUIDITY of half the liquidity with minimum amounts 0.5% under the current amounts, TAKE_PAIR");

await p.waitForSelector(".uni-seg button:has-text('Add liquidity')");
await p.click(".uni-seg button:has-text('Add liquidity')");
await p.fill("[data-role=amount0]", "1");
await p.waitForFunction(() => Number(document.querySelector("[data-role=amount1]").value) > 0);
await p.click(".uni-panel .uni-cta:has-text('Add liquidity')");
await p.waitForSelector("dialog.uni-dlg");
sent = await oneTx(p, () => p.click("dialog.uni-dlg .uni-cta"));
const last = sent.at(-1);
assert.deepEqual(sent.filter((c) => c.tx).map((c) => c.tx.signature), ["approve(address,uint256)", "approve(address,address,uint160,uint48)", "modifyLiquidities(bytes,uint256)"]);
assert.equal(last.entry, "__evm_call_value");
assert.ok(last.value > E18 && last.value < E18 + E18 / 100n);
assert.deepEqual(actsOf(last.tx.args[0]), [0x00, 0x12, 0x12, 0x14]);
ok("position #7: add 1 STRK (+ the tUSD it needs) is ONE transaction: tUSD approvals, modifyLiquidities(INCREASE_LIQUIDITY, CLOSE_CURRENCY x2, SWEEP) with ~1 STRK value");
await p.close();

// New position in the existing STRK/tUSD 0.30% pool, then in a new 1% pool.
p = await open("#/positions/new");
await connect(p);
await p.waitForSelector(".uni-tier[aria-pressed=true]:has-text('0.30%')");
assert.match(await p.locator(".uni-tier:has-text('1.00%')").innerText(), /not created/);
await p.fill("[data-role=amount0]", "2");
await p.waitForFunction(() => Number(document.querySelector("[data-role=amount1]").value) > 0);
assert.ok(Math.abs(Number(await p.inputValue("[data-role=amount1]")) - 0.5) < 1e-6);
await shot(p, "new-position-desktop");
await compactLayouts(p, "new-position-desktop");
await p.click(".uni-panel .uni-cta:has-text('Review')");
await p.waitForSelector("dialog.uni-dlg");
sent = await oneTx(p, () => p.click("dialog.uni-dlg .uni-cta"));
assert.deepEqual(actsOf(sent.at(-1).tx.args[0]), [0x02, 0x0d, 0x14]);
ok("new position, full range in STRK/tUSD 0.30%: 2 STRK needs 0.5 tUSD; ONE transaction: approvals, modifyLiquidities(MINT_POSITION, SETTLE_PAIR, SWEEP)");
await p.click(".uni-tier:has-text('1.00%')");
await p.waitForSelector("[data-role=start]");
await p.fill("[data-role=start]", "0.25");
await p.click(".uni-pct button:has-text('-10% / +10%')");
await p.fill("[data-role=amount0]", "1");
await p.waitForFunction(() => Number(document.querySelector("[data-role=amount1]").value) > 0);
await p.click(".uni-panel .uni-cta:has-text('Review')");
await p.waitForSelector("dialog.uni-dlg");
assert.match(await p.locator("dialog.uni-dlg").innerText(), /new pool/);
sent = await oneTx(p, () => p.click("dialog.uni-dlg .uni-cta"));
const initCall = sent.find((c) => c.tx && c.tx.name === "initializePool");
assert.ok(initCall);
assert.equal(initCall.tx.args[1], 1n << 95n);
assert.deepEqual([...initCall.tx.args[0]].map(String), [V4.ZERO, TUSD, "10000", "200", V4.ZERO]);
const mint = sent.at(-1);
const [, mp] = coder.decode(["bytes", "bytes[]"], mint.tx.args[0]);
const mm = coder.decode(["tuple(address,address,uint24,int24,address)", "int24", "int24", "uint256", "uint128", "uint128", "address", "bytes"], mp[0]);
assert.ok(Number(mm[1]) % 200 === 0 && Number(mm[2]) % 200 === 0 && mm[1] < tick1 && mm[2] > tick1);
ok("new pool STRK/tUSD 1%: starting price 0.25 is initializePool(key, sqrtPriceX96 2^95) before the mint, range -10%/+10% on ticks of spacing 200");
await p.close();
p = await open("#/positions/new", 390);
await p.waitForSelector(".uni-tier");
await shot(p, "new-position-mobile");
await compactLayouts(p, "new-position-mobile");
await p.close();

// ---------------------------------------------------------------- Cartridge Controller
// The real @cartridge/controller SDK in the page; https://x.cartridge.gg/*
// is routed to test/fixtures/fake-keychain.js (no network access to
// Cartridge), whose approved executes go to the mock chain.

const keychainJs = buildSync({ entryPoints: [new URL("./fixtures/fake-keychain.js", import.meta.url).pathname], bundle: true, format: "iife", write: false, logLevel: "error" }).outputFiles[0].text;
const keychainLog = [];
const execs = () => keychainLog.filter((e) => e.m === "execute").map((e) => e.sync);
// HdRegistry.account_of(low160) answers the account once register_account was sent.
let registered = false;
chain.onRegistry = (sel, cd) => {
  if (BigInt(sel) === BigInt(F.snSelector("account_of"))) return [registered && (cd[0] | (cd[1] << 128n)) === BigInt(ME) ? BigInt(ACCOUNT) : 0n];
};
chain.onExecute = (calls) => {
  if (calls.some((c) => BigInt(c.contract_address) === BigInt(REG) && c.entry_point === "register_account")) registered = true;
};
p = await open("");
const cartridgeReqs = [];
p.on("request", (r) => { if (r.url().startsWith("https://x.cartridge.gg/")) cartridgeReqs.push(r.url()); });
await p.route("https://x.cartridge.gg/**", async (route) => {
  const u = new URL(route.request().url());
  if (u.pathname === "/__hd_execute") return route.fulfill({ status: 200, contentType: "text/plain", body: chain.execute(JSON.parse(route.request().postData())) });
  if (u.pathname === "/__hd_log") { keychainLog.push(JSON.parse(route.request().postData())); return route.fulfill({ status: 204 }); }
  await route.fulfill({ status: 200, contentType: "text/html", body: `<!doctype html><script>window.__hdAccount=${JSON.stringify(ACCOUNT)}</script><script>${keychainJs}</script>` });
});
await page_ready(p);
await p.click("#app-wallet button:has-text('Connect wallet')");
const cbtn = p.locator("#app-wallet .wbtn.cartridge");
await cbtn.waitFor();
assert.equal(await cbtn.innerText(), "Cartridge Controller");
assert.deepEqual(cartridgeReqs, [], "nothing from x.cartridge.gg before the click");
await cbtn.click();
await p.waitForSelector("#app-wallet .dot.ok");
assert.match(await p.locator("#app-wallet").innerText(), /Controller\s+0x0123/);
assert.deepEqual(keychainLog.map((e) => e.m), ["connect"]);
ok("cartridge: \"Cartridge Controller\" loads @cartridge/controller on click and connects through the keychain iframe");

// Value: native STRK in (wallet_sendCalls with value) is STRK.approve + __evm_call_value, approved in the Controller window.
await p.fill("[data-role=sell]", "10");
await ctaText(p, /^Review swap$/);
await cta(p).click();
await p.waitForSelector("dialog.uni-dlg >> text=Confirm swap");
sent = await oneTx(p, () => p.click("dialog.uni-dlg button:has-text('Confirm swap')"));
assert.deepEqual(sent.map((c) => [c.to, c.entry]), [[BigInt(native.STRK.evm), "approve"], [BigInt(ROUTER), "__evm_call_value"]]);
assert.equal(sent[1].value, 10n * E18);
assert.deepEqual(execs(), [false, true], "without session policies the SDK asks the keychain, then opens its approval window");
ok("cartridge: swap 10 STRK is one Controller transaction: STRK.approve + __evm_call_value with value 10 STRK, approved in the Controller window");

// A batch: tUSD in is tUSD.approve, Permit2.approve, execute in one transaction.
await p.click(".uni-box >> nth=0 >> .uni-tok");
await p.click(`dialog.uni-dlg .uni-item[data-addr="${TUSD}"]`);
await p.click(".uni-box >> nth=1 >> .uni-tok");
await p.click(`dialog.uni-dlg .uni-item[data-addr="${V4.ZERO}"]`);
await p.fill("[data-role=sell]", "100");
await ctaText(p, /^Review swap$/);
await cta(p).click();
await p.waitForSelector("dialog.uni-dlg >> text=Confirm swap");
sent = await oneTx(p, () => p.click("dialog.uni-dlg button:has-text('Confirm swap')"));
assert.deepEqual(sent.map((c) => [c.to, c.tx.signature]), [[BigInt(TUSD), "approve(address,uint256)"], [BigInt(P2), "approve(address,address,uint160,uint48)"], [BigInt(ROUTER), "execute(bytes,bytes[],uint256)"]]);
ok("cartridge: swap 100 tUSD (wallet_sendCalls of 3 calls) is one Controller transaction: tUSD.approve, Permit2.approve, execute");

// register_account from the wallet bar (wallet.js execute, outside the shim).
const before = chain.sent.length;
await p.click("#app-wallet button:has-text('Enable receiving from contracts')");
await p.waitForSelector("#app-wallet >> text=receiving enabled", { timeout: 20000 });
assert.equal(chain.sent.length, before + 1);
assert.deepEqual(chain.sent.at(-1), [{ contract_address: F.hex64(REG), entry_point: "register_account", calldata: [] }]);
ok("cartridge: \"Enable receiving from contracts\" sends HdRegistry.register_account() through Controller");

// A reload reconnects without a click (keychain probe); Disconnect ends it.
await p.reload();
await p.waitForSelector("#app-wallet .dot.ok");
assert.match(await p.locator("#app-wallet").innerText(), /Controller/);
assert.equal(keychainLog.filter((e) => e.m === "connect").length, 1, "no second connect");
await p.click("#app-wallet button.wout");
await p.waitForSelector("#app-wallet button:has-text('Connect wallet')");
await p.waitForFunction(() => !localStorage.getItem("hd-wallet"));
assert.ok(keychainLog.some((e) => e.m === "disconnect"), "keychain logged out");
await p.reload();
await page_ready(p);
await p.waitForTimeout(500);
assert.equal(await p.locator("#app-wallet .dot.ok").count(), 0);
ok("cartridge: a reload reconnects silently; Disconnect logs out of the keychain and the next reload stays disconnected");
await p.close();
// Two console.error lines the SDK logs by design: the keychain's probe
// rejection (no account yet), and on disconnect starknet.js 10's WalletAccount
// reading accounts[0] of an empty list, which the SDK catches (provider.ts
// emitAccountsChanged).
for (let i = errors.length - 1; i >= 0; i--) if (/not connected|accountsChanged listener failed/.test(errors[i])) errors.splice(i, 1);

assert.ok(quotes.includes("in2") || quotes.includes("out2"));

// ---------------------------------------------------------------- desktop layout (1440 px)

const box = (pg, sel) => pg.locator(sel).first().boundingBox();
p = await open("#/swap");
await page_ready(p);
let main = await box(p, "#app-main");
const card = await box(p, ".uni-card");
assert.ok(card.width <= 482 && card.width >= 400, `swap card ${card.width} px wide`);
assert.ok(Math.abs(card.x + card.width / 2 - (main.x + main.width / 2)) < 2, "swap card centred in the page");
assert.ok(card.y < 900, "swap card starts above the fold at 900 px");
assert.equal(await p.locator(".uni-tok svg").count() >= 2, true, "token buttons have an SVG chevron");
assert.equal(await p.locator(".uni-tok .tico svg").count() >= 2, true, "token buttons have drawn token marks");
assert.equal(await p.locator(".uni-activity").isVisible(), false, "no empty 'Transactions from this page' section");
await p.click(".uni-box >> nth=0 >> .uni-tok");
await p.waitForSelector("dialog.uni-dlg .uni-x svg");
await p.click("dialog.uni-dlg .uni-x");
await p.close();
p = await open("#/explore");
await p.waitForSelector(`tr[data-pool="${id1}"] [data-k=vol]`);
main = await box(p, "#app-main");
const tbl = await box(p, ".uni-pools table");
assert.ok(tbl.width <= main.width + 1, `pools table ${tbl.width} px within ${main.width} px`);
assert.equal(await p.evaluate(() => document.documentElement.scrollWidth - window.innerWidth), 0);
await p.close();
p = await open(`#/pool/${id1}`);
await p.waitForSelector(".uni-chart svg path.ln");
const chartP = await box(p, ".uni-grid > div:first-child .uni-panel"), statsP = await box(p, ".uni-grid > div:nth-child(2) .uni-panel");
assert.ok(statsP.x > chartP.x + chartP.width - 1 && Math.abs(statsP.y - chartP.y) < 2, "chart and stats side by side");
// The price line ends level at the latest block (no last drop at the edge) and the x axis is time.
const dPath = await p.locator(".uni-chart svg path.ln").getAttribute("d");
assert.match(dPath, / H[\d.]+$/, "the step line ends with a horizontal segment");
await p.waitForFunction(() => [...document.querySelectorAll(".uni-chart text.ax")].some((t) => t.textContent === "now"));
assert.doesNotMatch(await p.locator(".uni-chart svg").textContent(), /block/);
await p.close();
p = await open("#/positions");
await connect(p);
await p.waitForSelector(".uni-pos[data-pos='8']");
const [t8, id8] = [await box(p, ".uni-pos[data-pos='8'] .uni-postitle b"), await box(p, ".uni-pos[data-pos='8'] .uni-posid")];
assert.ok(Math.abs((t8.y + t8.height / 2) - (id8.y + id8.height / 2)) < 3, "the #8 id sits on the title's line");
const cols7 = await p.locator(".uni-pos[data-pos='7'] .uni-poscol").evaluateAll((els) => els.map((e) => Math.round(e.getBoundingClientRect().x)));
const cols8 = await p.locator(".uni-pos[data-pos='8'] .uni-poscol").evaluateAll((els) => els.map((e) => Math.round(e.getBoundingClientRect().x)));
assert.deepEqual(cols7, cols8, "position cards share column positions");
await shot(p, "positions-desktop");
await compactLayouts(p, "positions-desktop");
await p.close();
ok("desktop 1440: swap card centred above the fold with drawn marks and SVG chevrons, close icon, pools table fits, pool chart beside stats with a time axis ending level at now, position cards aligned");
await browser.close();
srv.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
