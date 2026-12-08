// Browser smoke tests of the /apps/ pages (playwright-core with the installed
// Chrome; no browser download).
//
//   node test/apps-e2e.mjs [site data dir] [--no-live] [--shots DIR]
//
// Builds the site twice from the data dir (default registry/site/data,
// written by `hdreg site`):
// - live: token, NFT and vault pages read the Sepolia deployments (read-only:
//   starknet_call and starknet_getEvents only; no wallet, nothing sent).
// - mock: Morpho Blue and Uniswap v4 against test/mockchain.mjs (markets,
//   pools, periphery, a position, a native token and a faucet), with a test
//   signer whose calls are decoded and checked: each action is exactly one
//   wallet transaction with its approvals in order. The network is marked
//   dev so the page offers the signer.

import { chromium } from "playwright-core";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, getBytes, MaxUint256 } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import * as F from "../src/felt.js";
import * as V4 from "../src/apps/v4.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const data = args.find((a) => !a.startsWith("--") && args[args.indexOf(a) - 1] !== "--shots") || join(SITE, "data");
const live = !args.includes("--no-live");
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
if (!existsSync(join(data, "index.json"))) {
  console.error(`no ${join(data, "index.json")}: pass the site data dir (hdreg site writes registry/site/data)`);
  process.exit(2);
}
const tmp = mkdtempSync(join(tmpdir(), "hd-apps-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

function build(dataDir, out, state) {
  execFileSync("python3", [join(SITE, "build.py"), "--data", dataDir, "--out", out, "--state", state], { stdio: ["ignore", "ignore", "inherit"] });
}

const TYPES = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".json": "application/json", ".png": "image/png", ".webp": "image/webp", ".svg": "image/svg+xml" };
function serve(dir) {
  const srv = createServer((req, res) => {
    let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
    if (p.endsWith("/")) p += "index.html";
    const f = join(dir, p);
    if (!f.startsWith(dir) || !existsSync(f)) {
      res.writeHead(404);
      res.end();
      return;
    }
    res.writeHead(200, { "content-type": TYPES[extname(f)] || "application/octet-stream" });
    res.end(readFileSync(f));
  });
  return new Promise((r) => srv.listen(0, "127.0.0.1", () => r({ srv, base: `http://127.0.0.1:${srv.address().port}` })));
}

const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
async function open(base, path, setup) {
  const page = await browser.newPage({ viewport: { width: 1280, height: 900 } });
  page.on("pageerror", (e) => { errors.push(`${path}: ${e.message}`); if (process.env.HD_DEBUG) console.error("pageerror", path, e.message); });
  if (process.env.HD_DEBUG) page.on("console", (m) => console.error("console", m.type(), m.text()));
  page.on("console", (m) => { if (m.type() === "error") errors.push(`${path}: ${m.text()}`); });
  if (setup) await setup(page);
  await page.goto(base + path);
  return page;
}
const shot = async (page, name) => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };

// ---------------------------------------------------------------- live (Sepolia, read-only)

if (live) {
  const out = join(tmp, "live");
  build(data, out, join(SITE, "..", "state"));
  const { srv, base } = await serve(out);
  let p = await open(base, "/apps/");
  const idx = await p.locator("main").innerText();
  assert.match(idx, /token apps/);
  assert.equal(await p.locator("a[href='/developers/#provider']").count(), 1);
  ok("/apps/ lists the apps and links the provider reference");
  await p.close();

  p = await open(base, "/developers/");
  await p.waitForSelector("#provider");
  assert.match(await p.locator("#provider").innerText(), /eth_sendTransaction/);
  ok("/developers/ documents the EIP-1193 provider");
  await p.close();

  p = await open(base, "/apps/token/ena/");
  await p.waitForSelector(".tile:has-text('totalSupply')");
  assert.match(await p.locator(".tile", { hasText: "totalSupply" }).innerText(), /15,000,000,000 ENA/);
  ok("token page (ena): name, symbol, totalSupply read from Sepolia through ethers");
  await shot(p, "token-ena");
  await p.close();

  p = await open(base, "/apps/token/pudgy-penguins/");
  await p.waitForSelector(".tile:has-text('symbol')");
  assert.match(await p.locator(".tiles").first().innerText(), /PPG/);
  ok("NFT page (pudgy-penguins): collection read from Sepolia");
  await p.close();

  p = await open(base, "/apps/vault/ethena-susde/");
  await p.waitForSelector(".tile:has-text('cooldownDuration')");
  assert.match(await p.locator(".tiles").first().innerText(), /USDe/);
  assert.doesNotMatch(await p.locator("#app-main").innerText(), /\bnull\b|undefined|NaN/);
  ok("vault page (ethena-susde): asset, totals, share price and cooldownDuration");
  await shot(p, "vault-susde");
  await p.close();

  p = await open(base, "/apps/vault/frax-sfrxeth/");
  await p.waitForSelector(".tile:has-text('1 share')");
  ok("vault page (frax-sfrxeth): share price");
  await p.close();

  p = await open(base, "/contracts/morpho-blue/");
  assert.equal(await p.locator(".applink a[href='/apps/morpho/']").count(), 1);
  ok("contract pages link to their app");
  await p.close();
  srv.close();
}

// ---------------------------------------------------------------- mock chain: Morpho Blue and Uniswap v4

const index = JSON.parse(readFileSync(join(data, "index.json")));
const contract = (slug) => JSON.parse(readFileSync(join(data, "contracts", slug + ".json")));
const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = "0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0");
const HEAD = 19400000;
const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;

const mockData = join(tmp, "mockdata");
mkdirSync(join(mockData, "contracts"), { recursive: true });
const net = index.network;
index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true } };
writeFileSync(join(mockData, "index.json"), JSON.stringify(index));
for (const f of readdirSync(join(data, "contracts"))) copyFileSync(join(data, "contracts", f), join(mockData, "contracts", f));

const addr = (k) => "0x" + k.toString(16).padStart(40, "0");
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const TUSD = addr(0x1001n), TWETH = addr(0x1002n), ORACLE = addr(0x1003n), IRM = addr(0x1004n);
// Periphery: at its address in the site data when the data has a deployment
// (the data wins over registry state), else at a placeholder from mock state.
const periphery = (slug, k) => {
  try { const c = contract(slug); if (c.starknet?.alias) return [c.starknet.address, c.starknet.alias]; } catch {}
  return [sn(k), addr(k)];
};
const [ROUTER_SN, ROUTER] = periphery("uniswap-universal-router-v2", 0x2001n), [POSM_SN, POSM] = periphery("uniswap-v4-position-manager", 0x2002n);
const [SVIEW_SN, SVIEW] = periphery("uniswap-v4-state-view", 0x2003n), [QUOTER_SN, QUOTER] = periphery("uniswap-v4-quoter", 0x2004n);
const morphoC = contract("morpho-blue"), pmC = contract("uniswap-v4-pool-manager"), p2C = contract("uniswap-permit2");
const MORPHO = morphoC.starknet.alias, PM = pmC.starknet.alias, P2 = p2C.starknet.alias;
const stateDir = join(tmp, "state");
mkdirSync(stateDir);
const st = (k, a) => ({ address: sn(k), evm_address: a, deploy_block: HEAD - 1000 });
// The test USDe faucet (registry/oracles/src/Faucet.sol), registered under
// the FAUCETS slug build.py reads from registry state.
const [FAUCET_SN, FAUCET] = [sn(0x3001n), addr(0x3001n)];
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "uniswap-universal-router-v2": st(0x2001n, ROUTER), "uniswap-v4-position-manager": st(0x2002n, POSM), "uniswap-v4-state-view": st(0x2003n, SVIEW), "uniswap-v4-quoter": st(0x2004n, QUOTER),
  "faucet-usde": st(0x3001n, FAUCET),
} }));

const E18 = 10n ** 18n;
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function totalSupply() view returns (uint256)", "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)"];
// Allowances the account has given: "token:spender" -> amount (0 when unset).
const allowances = new Map();
const allowKey = (t, s) => `${t.toLowerCase()}:${s.toLowerCase()}`;
const token = (sym, self) => handler(ERC20, {
  symbol: () => [sym], name: () => [`Test ${sym}`], decimals: () => [18], balanceOf: () => [5000n * E18], totalSupply: () => [10n ** 9n * E18],
  allowance: ([, spender]) => [allowances.get(allowKey(self, spender)) ?? 0n],
}, chain);
chain.contract(sn(0x1001n), TUSD, token("TUSD", TUSD));
chain.contract(sn(0x1002n), TWETH, token("TWETH", TWETH));
const usdeC = contract("ethena-usde");
const USDE = usdeC.starknet.alias;
chain.contract(usdeC.starknet.address, USDE, token("USDe", USDE));
// A native Starknet token (STRK) linked at the low 160 bits of its address.
const NSTRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
const NSTRK = addr(NSTRK_SN & ((1n << 160n) - 1n));
const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));
chain.native(NSTRK_SN, NSTRK, {
  symbol: () => [shortStr("STRK")], name: () => [shortStr("Starknet Token")], decimals: () => [18n],
  balance_of: () => [1000n * E18, 0n], allowance: () => [0n, 0n], total_supply: () => [10n ** 9n * E18, 0n],
});

// Morpho Blue: TWETH collateral, TUSD loan, LLTV 86%, price 2000; and native
// STRK collateral, LLTV 77%. The account allows Morpho 50 TUSD already.
const MP = "(address,address,address,address,uint256)";
const params = [TUSD, TWETH, ORACLE, IRM, 86n * 10n ** 16n];
const params2 = [TUSD, NSTRK, ORACLE, IRM, 77n * 10n ** 16n];
const idOf = (p) => keccak256(coder.encode(["address", "address", "address", "address", "uint256"], p));
const marketId = idOf(params), marketId2 = idOf(params2);
allowances.set(allowKey(TUSD, MORPHO), 50n * E18);
const MORPHO_ABI = [`function idToMarketParams(bytes32) view returns ${MP}`,
  "function market(bytes32) view returns (uint128,uint128,uint128,uint128,uint128,uint128)", "function position(bytes32,address) view returns (uint256,uint128,uint128)",
  `function supply(${MP},uint256,uint256,address,bytes)`, `function borrow(${MP},uint256,uint256,address,address)`, `function repay(${MP},uint256,uint256,address,bytes)`,
  `function supplyCollateral(${MP},uint256,address,bytes)`];
chain.contract(morphoC.starknet.address, MORPHO, handler(MORPHO_ABI, {
  idToMarketParams: ([id]) => (id === marketId ? params : id === marketId2 ? params2 : [addr(0n), addr(0n), addr(0n), addr(0n), 0n]),
  market: () => [1000000n * E18, 1000000n * E18 * 10n ** 6n, 500000n * E18, 500000n * E18 * 10n ** 6n, 1765000000n, 0n],
  position: () => [100n * E18 * 10n ** 6n, 1000n * E18 * 10n ** 6n, E18],
}, chain));
chain.contract(sn(0x1003n), ORACLE, handler(["function price() view returns (uint256)"], { price: () => [2000n * 10n ** 36n] }, chain));
chain.contract(sn(0x1004n), IRM, handler([`function borrowRateView(${MP},(uint128,uint128,uint128,uint128,uint128,uint128)) view returns (uint256)`], { borrowRateView: () => [1585489599n] }, chain));
for (const [id, p] of [[marketId, params], [marketId2, params2]]) {
  chain.log(morphoC.starknet.address, [keccak256(Buffer.from(`CreateMarket(bytes32,${MP})`)), id], coder.encode(["address", "address", "address", "address", "uint256"], p), HEAD - 50);
}

// The faucet gives 100 USDe a day; once a claim is sent, 23 h are left.
const FAUCET_ABI = ["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)",
  "function cooldown(address) view returns (uint256)", "function claim()"];
let claimed = false;
chain.onExecute = (calls) => { if (calls.some((c) => BigInt(c.contract_address) === BigInt(FAUCET_SN))) claimed = true; };
chain.contract(FAUCET_SN, FAUCET, handler(FAUCET_ABI, {
  token: () => [USDE], amount: () => [100n * E18], period: () => [86400n], cooldown: () => [claimed ? 82800n : 0n],
}, chain));

// Uniswap v4: one TUSD / TWETH pool at price 1, a position #7 owned by the account.
const key = { currency0: TUSD, currency1: TWETH, fee: 3000, tickSpacing: 60, hooks: addr(0n) };
const pid = V4.poolId(key);
chain.contract(pmC.starknet.address, PM, handler(["function owner() view returns (address)"], {}, chain));
chain.log(pmC.starknet.address, [keccak256(Buffer.from("Initialize(bytes32,address,address,uint24,int24,address,uint160,int24)")), pid, "0x" + TUSD.slice(2).padStart(64, "0"), "0x" + TWETH.slice(2).padStart(64, "0")],
  coder.encode(["uint24", "int24", "address", "uint160", "int24"], [3000, 60, addr(0n), 1n << 96n, 0]), HEAD - 40);
chain.contract(p2C.starknet.address, P2, handler(["function allowance(address,address,address) view returns (uint160,uint48,uint48)"], { allowance: () => [0n, 0n, 0n] }, chain));
chain.contract(SVIEW_SN, SVIEW, handler(["function getSlot0(bytes32) view returns (uint160,int24,uint24,uint24)", "function getLiquidity(bytes32) view returns (uint128)"],
  { getSlot0: () => [1n << 96n, 0, 0, 3000], getLiquidity: () => [10n ** 21n] }, chain));
chain.contract(QUOTER_SN, QUOTER, handler([`function quoteExactInputSingle(((address,address,uint24,int24,address),bool,uint128,bytes)) returns (uint256,uint256)`],
  { quoteExactInputSingle: ([p]) => [(p[2] * 997n) / 1000n, 100000n] }, chain));
chain.contract(ROUTER_SN, ROUTER, handler(["function execute(bytes,bytes[],uint256) payable"], {}, chain));
const info = (BigInt(pid) & ~((1n << 56n) - 1n)) | (BigInt.asUintN(24, 600n) << 32n) | (BigInt.asUintN(24, -600n) << 8n);
chain.contract(POSM_SN, POSM, handler(["function ownerOf(uint256) view returns (address)", `function getPoolAndPositionInfo(uint256) view returns ((address,address,uint24,int24,address),uint256)`,
  "function getPositionLiquidity(uint256) view returns (uint128)"],
{ ownerOf: () => [ME], getPoolAndPositionInfo: () => [[TUSD, TWETH, 3000, 60, addr(0n)], info], getPositionLiquidity: () => [10n ** 20n] }, chain));
chain.log(POSM_SN, [keccak256(Buffer.from("Transfer(address,address,uint256)")), "0x" + "00".repeat(32), "0x" + ME.slice(2).padStart(64, "0"), "0x" + (7).toString(16).padStart(64, "0")], "0x", HEAD - 30);

const mockOut = join(tmp, "mock");
build(mockData, mockOut, stateDir);
const { srv, base } = await serve(mockOut);

async function mockPage(path) {
  return open(base, path, async (page) => {
    await page.route("http://mock.rpc/**", async (route) => {
      const body = JSON.parse(route.request().postData());
      const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
      await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
    });
    await page.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
    await page.addInitScript((account) => {
      window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: account, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
    }, ACCOUNT);
  });
}

async function connect(page) {
  await page.click("#app-wallet button:has-text('Connect wallet')");
  await page.click("#app-wallet .wbtn.dev");
  await page.waitForSelector("#app-wallet .dot.ok");
  assert.doesNotMatch(await page.locator("#app-wallet").innerText(), /null|undefined/);
}

/// The EVM call of a sent Starknet call, parsed by iface.
function decodeSent(call, iface) {
  assert.ok(call.entry_point === "__evm_call" || call.entry_point === "__evm_call_value", call.entry_point);
  const felts = call.calldata.map(BigInt);
  const data = "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
  return iface.parseTransaction({ data });
}
const toAlias = (call) => [...chain.byAlias].find(([, s]) => s === BigInt(call.contract_address))?.[0];
/// The calls of one wallet transaction as [{ to (alias), tx }].
const decodeAll = (calls, iface) => calls.map((c) => ({ to: toAlias(c), tx: decodeSent(c, iface) }));
async function waitSent(page, k) {
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length >= k, k, { timeout: 20000 });
}
/// The one wallet transaction an action sends: waits until the page has
/// sent exactly one more and shows it succeeded; returns its Starknet calls.
async function oneTx(page, before, okCount) {
  await waitSent(page, okCount);
  assert.equal(chain.sent.length, before + 1, "exactly one wallet transaction");
  return chain.sent.at(-1);
}
// The calls a single-transaction action lists for the user before the wallet opens.
async function listed(page) {
  return page.locator(".txlist .tx").first().locator("ol.calls li").allInnerTexts();
}
const all = new Interface(["function approve(address,uint256) returns (bool)", "function approve(address,address,uint160,uint48)", "function execute(bytes,bytes[],uint256) payable",
  "function modifyLiquidities(bytes,uint256) payable", "function claim()"]);

// Morpho
let p = await mockPage("/apps/morpho/");
await p.waitForSelector("td:has-text('86%')");
const row = await p.locator(".apanel table tbody tr", { hasText: "TWETH / TUSD" }).innerText();
assert.match(row, /2,000/);
assert.match(row, /50\.00%/);
assert.match(row, /5\.1[0-9]%/);
ok("morpho: market from CreateMarket logs: LLTV, oracle price, utilization, borrow APY");

// The faucet before and after connecting.
const fbtn = p.locator(".apanel button:has-text('Get test USDe')");
await fbtn.waitFor();
assert.ok(await fbtn.isDisabled());
assert.match(await p.locator(".fstatus").innerText(), /Connect a wallet to claim/);
assert.match(await p.locator(".apanel", { has: p.locator("button:has-text('Get test USDe')") }).innerText(), /100 USDe per account every 1 d/);
await connect(p);
await p.waitForSelector(".fstatus:has-text('You can claim now')");
let before = chain.sent.length;
await fbtn.click();
let sent = await oneTx(p, before, 1);
assert.equal(sent.length, 1);
assert.equal(toAlias(sent[0]), BigInt(FAUCET));
assert.equal(decodeSent(sent[0], all).name, "claim");
await p.waitForSelector(".fstatus:has-text('Your next claim opens in 23 h')");
assert.ok(await fbtn.isDisabled());
ok("morpho: \"Get test USDe\" is one transaction calling Faucet.claim(); then the cooldown from cooldown(you) shows 23 h and the button is off");

await p.click("button.lnk:has-text('TWETH / TUSD')");
await p.waitForSelector(".tile:has-text('health factor')");
const pos = await p.locator(".mdetail .tiles").nth(1).innerText();
assert.match(pos, /1\.720/);
assert.match(pos, /1,720 TUSD/);
ok("morpho: position, max borrow 1,720 TUSD and health factor 1.720 from the oracle");
const panelOf = (title) => p.locator(".aforms .apanel").filter({ has: p.locator(`h2:text-is("${title}")`) });
const mIface = new Interface(MORPHO_ABI);
let oks = 1;
/// Fill a Morpho form and send it; waits for the market view to reload. Returns the transaction's calls.
async function morpho(title, value) {
  const old = await p.$(".mdetail");
  const k = chain.sent.length;
  await panelOf(title).locator("input").fill(value);
  await panelOf(title).locator(`button:text-is("${title}")`).click();
  const calls = await oneTx(p, k, ++oks);
  await old.waitForElementState("hidden");
  await p.waitForSelector(".mdetail .aforms");
  return calls;
}
sent = await morpho("Supply", "100");
let d = decodeAll(sent, all);
assert.equal(sent.length, 2);
assert.equal(d[0].to, BigInt(TUSD));
assert.equal(d[0].tx.signature, "approve(address,uint256)");
assert.equal(d[0].tx.args[0].toLowerCase(), MORPHO.toLowerCase());
assert.equal(d[0].tx.args[1], 100n * E18);
let tx = decodeSent(sent[1], mIface);
assert.equal(tx.name, "supply");
assert.deepEqual([...tx.args[0]].map(String), params.map(String));
assert.equal(tx.args[1], 100n * E18);
assert.equal(tx.args[3].toLowerCase(), ME);
assert.equal(toAlias(sent[1]), BigInt(MORPHO));
assert.deepEqual(await listed(p), ["TUSD.approve(Morpho, 100 TUSD)", "Morpho.supply(TWETH/TUSD, 100 TUSD, 0 shares, you, 0x)"]);
ok("morpho: supply 100 TUSD (allowance 50) is one transaction: TUSD.approve(Morpho, 100e18), Morpho.supply(market, 100e18, 0, you, 0x), listed in the page");

sent = await morpho("Borrow", "10");
assert.equal(sent.length, 1);
tx = decodeSent(sent[0], mIface);
assert.equal(tx.name, "borrow");
assert.equal(tx.args[1], 10n * E18);
ok("morpho: borrow 10 TUSD is one transaction with one call (eth_sendTransaction)");

sent = await morpho("Repay", "10");
assert.equal(sent.length, 1);
tx = decodeSent(sent[0], mIface);
assert.equal(tx.name, "repay");
assert.equal(tx.args[1], 10n * E18);
ok("morpho: repay 10 TUSD with 50 allowed skips the approval: one transaction, Morpho.repay only");

sent = await morpho("Supply collateral", "1");
d = decodeAll(sent, all);
assert.equal(sent.length, 2);
assert.equal(d[0].to, BigInt(TWETH));
assert.equal(d[0].tx.args[0].toLowerCase(), MORPHO.toLowerCase());
assert.equal(d[0].tx.args[1], E18);
tx = decodeSent(sent[1], mIface);
assert.equal(tx.name, "supplyCollateral");
assert.equal(tx.args[1], E18);
ok("morpho: supplyCollateral 1 TWETH is one transaction: TWETH.approve(Morpho, 1e18), Morpho.supplyCollateral");

await p.click("button.lnk:has-text('STRK / TUSD')");
await p.waitForSelector(".mdetail .apanel h2:text-is('STRK / TUSD')");
await p.waitForSelector(".mdetail .aforms");
sent = await morpho("Supply collateral", "5");
assert.equal(sent.length, 2);
// The native token's own approve entry point, with Morpho's Starknet address and a u256 (low, high).
assert.equal(sent[0].entry_point, "approve");
assert.equal(BigInt(sent[0].contract_address), NSTRK_SN);
assert.deepEqual(sent[0].calldata.map(BigInt), [BigInt(morphoC.starknet.address), 5n * E18, 0n]);
tx = decodeSent(sent[1], mIface);
assert.equal(tx.name, "supplyCollateral");
assert.deepEqual([...tx.args[0]].map((x) => String(x).toLowerCase()), params2.map((x) => String(x).toLowerCase()));
assert.equal(tx.args[1], 5n * E18);
ok("morpho: supplyCollateral 5 native STRK is one transaction: STRK approve entry point (Morpho, 5e18), Morpho.supplyCollateral");
await shot(p, "morpho");
await p.close();

// Uniswap v4
const sent0 = chain.sent.length;
p = await mockPage("/apps/uniswap/");
await p.waitForSelector("td:has-text('TUSD / TWETH')");
assert.match(await p.locator(".apanel table").nth(1).innerText(), /1 TUSD = 1 TWETH/);
// Each periphery row is "deployed" with an EVM address or "not deployed yet" with none.
const rows = p.locator(".apanel table").first().locator("tbody tr");
const nRows = await rows.count();
assert.ok(nRows >= 6);
let undeployed = 0;
for (let i = 0; i < nRows; i++) {
  const t = await rows.nth(i).innerText();
  if (/not deployed yet/.test(t)) { undeployed++; assert.match(t, /\t-\t/); } else assert.match(t, /deployed/);
}
ok(`uniswap: pool from Initialize logs, price from StateView; periphery from registry state (${nRows - undeployed} of ${nRows} deployed)`);
await connect(p);
await p.waitForSelector(".fstatus:has-text('Your next claim opens in 23 h')");
assert.ok(await p.locator(".apanel button:has-text('Get test USDe')").isDisabled());
ok("uniswap: the faucet panel shows the account's cooldown and keeps the button off");
const swap = p.locator(".aforms .apanel").filter({ has: p.locator("h2:text-is('Swap')") });
await swap.locator("input").first().fill("1");
await p.waitForSelector("text=quote");
await p.waitForFunction(() => [...document.querySelectorAll(".aforms input")].some((i) => i.value.startsWith("0.992")));
ok("uniswap: V4Quoter quote 0.997 TWETH and the minimum out with 0.5% slippage");
await swap.locator("button:has-text('Swap')").click();
sent = await oneTx(p, sent0, 1);
const s1 = decodeAll(sent, all);
assert.equal(s1.length, 3);
assert.equal(s1[0].tx.signature, "approve(address,uint256)");
assert.equal(s1[0].to, BigInt(TUSD));
assert.equal(s1[0].tx.args[0].toLowerCase(), P2.toLowerCase());
assert.equal(s1[0].tx.args[1], MaxUint256);
assert.equal(s1[1].to, BigInt(P2));
assert.equal(s1[1].tx.signature, "approve(address,address,uint160,uint48)");
assert.equal(s1[1].tx.args[0].toLowerCase(), TUSD.toLowerCase());
assert.equal(s1[1].tx.args[1].toLowerCase(), ROUTER.toLowerCase());
assert.equal(s1[1].tx.args[2], E18);
assert.equal(s1[2].to, BigInt(ROUTER));
assert.equal(s1[2].tx.name, "execute");
assert.equal(s1[2].tx.args[0], "0x10");
const [acts] = coder.decode(["bytes", "bytes[]"], s1[2].tx.args[1][0]);
assert.deepEqual([...getBytes(acts)], [0x06, 0x0c, 0x0f]);
const shown = await listed(p);
assert.equal(shown.length, 3);
assert.match(shown[0], /^TUSD\.approve\(Permit2, unlimited\)$/);
assert.match(shown[1], /^Permit2\.approve\(TUSD, UniversalRouter, 1 TUSD, 30 days\)$/);
assert.match(shown[2], /^UniversalRouter\.execute\(V4_SWAP/);
assert.match(await p.locator(".txlist .tx").first().innerText(), /1 transaction, 3 calls, executed in order/);
ok("uniswap: swap is ONE transaction: TUSD.approve(Permit2), Permit2.approve(TUSD, router), router.execute(V4_SWAP: SWAP_EXACT_IN_SINGLE, SETTLE_ALL, TAKE_ALL), listed in the page");

const liq = p.locator(".aforms .apanel").filter({ has: p.locator("h2:text-is('Add liquidity')") });
await liq.locator("input").nth(2).fill("1");
await liq.locator("input").nth(3).fill("1");
await p.waitForSelector("text=uses 1 TUSD");
const sent1 = chain.sent.length;
await liq.locator("button:has-text('Add liquidity')").click();
sent = await oneTx(p, sent1, 2);
const s2 = decodeAll(sent, all);
assert.deepEqual(s2.map((c) => [c.to, c.tx.signature]), [
  [BigInt(TUSD), "approve(address,uint256)"], [BigInt(P2), "approve(address,address,uint160,uint48)"],
  [BigInt(TWETH), "approve(address,uint256)"], [BigInt(P2), "approve(address,address,uint160,uint48)"],
  [BigInt(POSM), "modifyLiquidities(bytes,uint256)"],
]);
assert.equal(s2[1].tx.args[1].toLowerCase(), POSM.toLowerCase());
assert.equal(s2[3].tx.args[0].toLowerCase(), TWETH.toLowerCase());
const [macts] = coder.decode(["bytes", "bytes[]"], s2[4].tx.args[0]);
assert.deepEqual([...getBytes(macts)], [0x02, 0x0d]);
ok("uniswap: add liquidity is ONE transaction: approve(Permit2) and Permit2.approve(PositionManager) per token, then modifyLiquidities(MINT_POSITION, SETTLE_PAIR)");

await p.waitForSelector("td:has-text('#7')");
assert.match(await p.locator("tr:has-text('#7')").innerText(), /\[-600, 600\]/);
const sent2 = chain.sent.length;
await p.locator("tr:has-text('#7') button:has-text('Remove')").click();
sent = await oneTx(p, sent2, 3);
assert.equal(sent.length, 1);
const [racts] = coder.decode(["bytes", "bytes[]"], decodeSent(sent[0], all).args[0]);
assert.deepEqual([...getBytes(racts)], [0x03, 0x11]);
ok("uniswap: position #7 from Transfer logs; removing 100% is BURN_POSITION, TAKE_PAIR");
await shot(p, "uniswap");
await p.close();

// Token page: the faucet shows on its token's page only.
p = await mockPage("/apps/token/ethena-usde/");
await p.waitForSelector(".tile:has-text('totalSupply')");
await p.locator(".apanel button:has-text('Get test USDe')").waitFor();
await p.close();
const cfgOf = (path) => JSON.parse(readFileSync(join(mockOut, path, "index.html"), "utf8").match(/<script type="application\/json" id="hd-app">(.*?)<\/script>/s)[1]);
assert.deepEqual(cfgOf("apps/token/ethena-usde").faucets.map((f) => f.evm.toLowerCase()), [FAUCET]);
const other = readdirSync(join(mockOut, "apps", "token")).find((s) => s !== "ethena-usde" && cfgOf(`apps/token/${s}`).standard === "erc20");
assert.deepEqual(cfgOf(`apps/token/${other}`).faucets, []);
ok(`token pages: ethena-usde offers "Get test USDe"; other tokens (${other}) have no faucet`);
srv.close();

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
