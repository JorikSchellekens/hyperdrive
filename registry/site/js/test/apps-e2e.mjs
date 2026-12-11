// Browser smoke tests of the /apps/ pages (playwright-core with the installed
// Chrome; no browser download).
//
//   node test/apps-e2e.mjs [site data dir] [--no-live] [--shots DIR]
//
// Builds the site twice from the data dir (default registry/site/data,
// written by `hdreg site`):
// - live: home, /apps/, token and app pages read the Sepolia deployments (read-only:
//   starknet_call and starknet_getEvents only; no wallet, nothing sent).
// - mock: Morpho Blue against test/mockchain.mjs (markets,
//   a native token and a faucet; Uniswap v4 is test/uniswap-e2e.mjs), with a test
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
import { desktopLayout, mobileLayout, tabletLayout, snap } from "./layout.mjs";

// build.py STRK_FAUCET: the faucet Starknet's docs link.
const STRK_FAUCET = "https://faucet.starknet.io/";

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
const shot = async (page, name) => { if (shots) await snap(page, shots, name); };

// ---------------------------------------------------------------- live (Sepolia, read-only)

if (live) {
  const out = join(tmp, "live");
  build(data, out, join(SITE, "..", "state"));
  const { srv, base } = await serve(out);

  // Home: the testnet eyebrow, Governance in the live table, the onboarding strip.
  let p = await open(base, "/");
  assert.match(await p.locator(".eyebrow").innerText(), /testnet/);
  assert.equal(await p.locator(".hero a[href='/governance/']").count(), 1);
  assert.equal(await p.locator("nav.main a[href='/governance/']").count(), 1);
  // The governance band after the hero: numbers read from Sepolia, Vote and Delegate.
  await p.waitForSelector(".govband #gov-numbers.filled [data-k='quorum']:not([hidden])", { timeout: 30000 });
  assert.match(await p.locator(".govband [data-k='vstrk']").innerText(), /\d[\d,.]*\s+vSTRK locked/);
  assert.equal(await p.locator(".govband a[href='/governance/#/proposals']").count(), 1);
  assert.equal(await p.locator(".govband a[href='/governance/#/delegate']").count(), 1);
  assert.match(await p.locator("table", { hasText: "Governance" }).first().innerText(), /Vote and propose/);
  assert.equal(await p.locator(`.onboard a[href='${STRK_FAUCET}']`).count(), 1);
  await desktopLayout(p, "/");
  await tabletLayout(p, "/");
  await mobileLayout(p, "/");
  ok("home: testnet eyebrow, Governance nav item, band with live vSTRK and quorum, Governance row and hero link, onboarding with the Starknet faucet; no overflow at 1440 and 390");
  await p.close();

  p = await open(base, "/apps/");
  const idx = await p.locator("main").innerText();
  for (const app of ["Uniswap v4", "Morpho", "ENS", "Seaport", "Governance", "EAS"]) assert.match(idx, new RegExp(app));
  assert.equal(await p.locator(".appcard").count(), 6);
  assert.equal(await p.locator("a[href='/developers/#provider']").count(), 1);
  assert.match(await p.locator(".applist").innerText(), /hyperdrive Test USD Vault/);
  assert.doesNotMatch(idx, /Steakhouse USDC\b(?! MetaMorpho)/);
  await desktopLayout(p, "/apps/");
  await tabletLayout(p, "/apps/");
  await mobileLayout(p, "/apps/");
  ok("/apps/: one card per app, tokens and vaults below, the vault by its on-chain name; no overflow");
  await p.close();

  p = await open(base, "/developers/");
  await p.waitForSelector("#provider");
  assert.match(await p.locator("#provider").innerText(), /eth_sendTransaction/);
  ok("/developers/ documents the EIP-1193 provider");
  await p.close();

  // Search: an app ranks above the contracts it uses.
  p = await open(base, "/contracts/");
  await p.fill("#gq", "uniswap");
  await p.waitForSelector("#gres a[role=option]");
  assert.equal(await p.locator("#gres a[role=option]").first().getAttribute("href"), "/apps/uniswap/");
  ok("search: \"uniswap\" lists the Uniswap v4 app first");
  await p.close();

  p = await open(base, "/apps/token/metamorpho-steakhouse-usdc/");
  assert.equal(await p.locator("h1").innerText(), "hyperdrive Test USD Vault");
  await p.waitForSelector(".tile:has-text('Total supply')");
  assert.match(await p.locator(".tiles").first().innerText(), /hdtUSD/);
  assert.doesNotMatch(await p.locator("#app-main").innerText(), /\bnull\b|undefined|NaN/);
  await desktopLayout(p, "token");
  await tabletLayout(p, "token");
  await mobileLayout(p, "token");
  ok("token page (vault shares, ERC20): on-chain name, symbol and total supply read from Sepolia through ethers");
  await shot(p, "token-hdtusd");
  await p.close();

  p = await open(base, "/apps/token/ens-base-registrar/");
  assert.equal(await p.locator("h1").innerText(), "ENS .eth names");
  await p.waitForSelector(".tile:has-text('EVM address')");
  const labels = await p.locator(".tiles").first().locator(".tile .k").allInnerTexts();
  assert.ok(!labels.includes("Name") && !labels.includes("Symbol"), `empty name and symbol are hidden: ${labels}`);
  ok("NFT page (ENS .eth names): titled by what it holds; the registrar's empty name and symbol are not shown");
  await p.close();

  p = await open(base, "/contracts/morpho-blue/");
  assert.equal(await p.locator(".applink a[href='/apps/morpho/']").count(), 1);
  assert.match(await p.locator(".chain").nth(1).innerText(), /EVM address on Starknet/);
  assert.match(await p.locator("#attestations").innerText(), /hyperdrive maintainer/);
  await tabletLayout(p, "/contracts/morpho-blue/");
  await mobileLayout(p, "/contracts/morpho-blue/");
  ok("contract page: app link, the EVM address row, attesters labelled");
  await p.close();

  // Every app page: one-row header with the wallet, first control above the fold, nothing wider than a phone.
  for (const path of ["/apps/uniswap/", "/apps/morpho/", "/apps/ens/", "/apps/seaport/", "/governance/"]) {
    p = await open(base, path);
    await p.waitForFunction(() => !document.querySelector("#app-main .app-load"), null, { timeout: 30000 });
    await p.waitForTimeout(1500);
    await desktopLayout(p, path);
    await tabletLayout(p, path);
    await mobileLayout(p, path);
    await p.close();
  }
  ok("app pages (uniswap, morpho, ens, seaport, governance): one-row header, first control above the fold at 1440 x 900, no overflow at 390");
  for (const path of ["/how-it-works/", "/contracts/"]) {
    p = await open(base, path);
    await tabletLayout(p, path);
    await mobileLayout(p, path);
    await p.close();
  }
  ok("/how-it-works/ and /contracts/: no overflow at 390");
  srv.close();
}

// ---------------------------------------------------------------- mock chain: Morpho Blue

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
// The test tUSD faucet (registry/oracles/src/Faucet.sol), registered under
// the FAUCETS slug build.py reads from registry state.
const [FAUCET_SN, FAUCET] = [sn(0x3001n), addr(0x3001n)];
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "uniswap-universal-router-v2": st(0x2001n, ROUTER), "uniswap-v4-position-manager": st(0x2002n, POSM), "uniswap-v4-state-view": st(0x2003n, SVIEW), "uniswap-v4-quoter": st(0x2004n, QUOTER),
  "faucet-tusd": st(0x3001n, FAUCET), "test-usd": st(0x1001n, TUSD),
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

// The faucet gives 100 TUSD a day; once a claim is sent, 23 h are left.
const FAUCET_ABI = ["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)",
  "function cooldown(address) view returns (uint256)", "function claim()"];
let claimed = false;
chain.onExecute = (calls) => { if (calls.some((c) => BigInt(c.contract_address) === BigInt(FAUCET_SN))) claimed = true; };
chain.contract(FAUCET_SN, FAUCET, handler(FAUCET_ABI, {
  token: () => [TUSD], amount: () => [100n * E18], period: () => [86400n], cooldown: () => [claimed ? 82800n : 0n],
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
let p = await mockPage("/apps/morpho/#borrow");
// The Morpho app's flows are in test/morpho-e2e.mjs; here only the faucet on its page.
await p.waitForSelector(".mtable tbody tr:has-text('TWETH / TUSD')");
assert.match(await p.locator(".mtable tbody tr", { hasText: "TWETH / TUSD" }).innerText(), /86%/);
ok("morpho: market from CreateMarket logs (flows: test/morpho-e2e.mjs)");

// The faucet: one card under the header; "Connect wallet to claim" opens the wallet menu.
assert.equal(await p.locator(".faucet-card").count(), 1);
assert.equal(await p.locator(".apanel button:has-text('Get test')").count(), 0, "no faucet panel inside the app's tabs");
const cbtn = p.locator("#faucet button:has-text('Connect wallet to claim')");
await cbtn.waitFor();
assert.match(await p.locator("#faucet").innerText(), /Test TUSD: 100 per day, no value/);
await cbtn.click();
await p.waitForSelector("#app-wallet .wpop .wbtn.dev");
await p.click("#app-wallet .wbtn.dev");
await p.waitForSelector("#app-wallet .dot.ok");
assert.match(await p.locator("#app-wallet .wchip").innerText(), /Test signer\s+0x0123/);
assert.doesNotMatch(await p.locator("#app-wallet").innerText(), /msg\.sender|null|undefined/);
await p.click("#app-wallet .wchip");
assert.match(await p.locator("#app-wallet .wpop").innerText(), /EVM address used by the contracts[\s\S]*0x89ab/i);
await p.keyboard.press("Escape");
ok("wallet: one chip (name and Starknet address); the EVM address is in its popover");
const fbtn = p.locator("#faucet button:has-text('Get test TUSD')");
await p.waitForSelector(".fstatus:has-text('You can claim now')");
let before = chain.sent.length;
await fbtn.click();
let sent = await oneTx(p, before, 1);
assert.equal(sent.length, 1);
assert.equal(toAlias(sent[0]), BigInt(FAUCET));
assert.equal(decodeSent(sent[0], all).name, "claim");
// The success toast says what changed and offers the next step (on Morpho: lend it in Earn).
await p.waitForSelector(".toast.ok:has-text('added to your account')");
assert.equal(await p.locator(".toast.ok .toast-more button:has-text('in Earn')").count(), 1);
assert.match(await p.locator(".toast.ok").innerText(), /View on Voyager/);
await p.waitForSelector(".fstatus:has-text('Your next claim opens in 23 h')");
assert.ok(await fbtn.isDisabled());
assert.equal(await p.locator("#faucet a[href='https://faucet.starknet.io/']").count(), 1);
ok("faucet: \"Get test TUSD\" is one transaction calling Faucet.claim(); the toast says what changed, links Voyager and offers the next step; then the cooldown shows 23 h and the button is off; the card links the STRK faucet for fees");
await desktopLayout(p, "mock morpho");
await tabletLayout(p, "mock morpho");
await mobileLayout(p, "mock morpho");

await p.close();

// Uniswap v4: test/uniswap-e2e.mjs (self-contained, its own mock pools and positions).

// Token pages: a faucet only on its own token's page (tUSD has none in the catalog).
const cfgOf = (path) => JSON.parse(readFileSync(join(mockOut, path, "index.html"), "utf8").match(/<script type="application\/json" id="hd-app">(.*?)<\/script>/s)[1]);
assert.deepEqual(cfgOf("apps/morpho").faucets.map((f) => f.evm.toLowerCase()), [FAUCET]);
const erc20s = readdirSync(join(mockOut, "apps", "token")).filter((s) => cfgOf(`apps/token/${s}`).standard === "erc20");
for (const s of erc20s) assert.deepEqual(cfgOf(`apps/token/${s}`).faucets, [], s);
ok(`token pages (${erc20s.join(", ")}) have no faucet; the Morpho page has the tUSD faucet`);
srv.close();

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
