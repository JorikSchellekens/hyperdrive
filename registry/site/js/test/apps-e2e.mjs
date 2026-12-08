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
//   pools, periphery and a position), with a test signer whose calls are
//   decoded and checked; the network is marked dev so the page offers it.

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
  await p.waitForSelector("#provider");
  const idx = await p.locator("main").innerText();
  assert.match(idx, /token apps/);
  ok("/apps/ lists the apps and documents the provider");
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
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "uniswap-universal-router-v2": st(0x2001n, ROUTER), "uniswap-v4-position-manager": st(0x2002n, POSM), "uniswap-v4-state-view": st(0x2003n, SVIEW), "uniswap-v4-quoter": st(0x2004n, QUOTER),
} }));

const E18 = 10n ** 18n;
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)"];
const token = (sym) => handler(ERC20, {
  symbol: () => [sym], name: () => [`Test ${sym}`], decimals: () => [18], balanceOf: () => [5000n * E18],
  allowance: ([, spender]) => [spender.toLowerCase() === MORPHO.toLowerCase() ? MaxUint256 : 0n],
}, chain);
chain.contract(sn(0x1001n), TUSD, token("TUSD"));
chain.contract(sn(0x1002n), TWETH, token("TWETH"));

// Morpho Blue: one market, TWETH collateral, TUSD loan, LLTV 86%, price 2000.
const MP = "(address,address,address,address,uint256)";
const params = [TUSD, TWETH, ORACLE, IRM, 86n * 10n ** 16n];
const marketId = keccak256(coder.encode(["address", "address", "address", "address", "uint256"], params));
const MORPHO_ABI = [`function idToMarketParams(bytes32) view returns ${MP}`,
  "function market(bytes32) view returns (uint128,uint128,uint128,uint128,uint128,uint128)", "function position(bytes32,address) view returns (uint256,uint128,uint128)",
  `function supply(${MP},uint256,uint256,address,bytes)`, `function borrow(${MP},uint256,uint256,address,address)`, `function repay(${MP},uint256,uint256,address,bytes)`];
chain.contract(morphoC.starknet.address, MORPHO, handler(MORPHO_ABI, {
  idToMarketParams: ([id]) => (id === marketId ? params : [addr(0n), addr(0n), addr(0n), addr(0n), 0n]),
  market: () => [1000000n * E18, 1000000n * E18 * 10n ** 6n, 500000n * E18, 500000n * E18 * 10n ** 6n, 1765000000n, 0n],
  position: () => [100n * E18 * 10n ** 6n, 1000n * E18 * 10n ** 6n, E18],
}, chain));
chain.contract(sn(0x1003n), ORACLE, handler(["function price() view returns (uint256)"], { price: () => [2000n * 10n ** 36n] }, chain));
chain.contract(sn(0x1004n), IRM, handler([`function borrowRateView(${MP},(uint128,uint128,uint128,uint128,uint128,uint128)) view returns (uint256)`], { borrowRateView: () => [1585489599n] }, chain));
chain.log(morphoC.starknet.address, [keccak256(Buffer.from(`CreateMarket(bytes32,${MP})`)), marketId], coder.encode(["address", "address", "address", "address", "uint256"], params), HEAD - 50);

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

/// The EVM call of a sent Starknet call: { to (alias), tx: parsed by iface }.
function decodeSent(call, iface) {
  assert.ok(call.entry_point === "__evm_call" || call.entry_point === "__evm_call_value", call.entry_point);
  const felts = call.calldata.map(BigInt);
  const data = "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
  return iface.parseTransaction({ data });
}
const toAlias = (call) => [...chain.byAlias].find(([, s]) => s === BigInt(call.contract_address))?.[0];
async function waitSent(page, k) {
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length >= k, k, { timeout: 20000 });
}

// Morpho
let p = await mockPage("/apps/morpho/");
await p.waitForSelector("td:has-text('86%')");
const row = await p.locator(".apanel table tbody tr").first().innerText();
assert.match(row, /TWETH \/ TUSD/);
assert.match(row, /2,000/);
assert.match(row, /50\.00%/);
assert.match(row, /5\.1[0-9]%/);
ok("morpho: market from CreateMarket logs: LLTV, oracle price, utilization, borrow APY");
await connect(p);
await p.click("button.lnk:has-text('TWETH / TUSD')");
await p.waitForSelector(".tile:has-text('health factor')");
const pos = await p.locator(".mdetail .tiles").nth(1).innerText();
assert.match(pos, /1\.720/);
assert.match(pos, /1,720 TUSD/);
ok("morpho: position, max borrow 1,720 TUSD and health factor 1.720 from the oracle");
const panelOf = (title) => p.locator(".aforms .apanel").filter({ has: p.locator(`h2:text-is("${title}")`) });
await panelOf("Supply").locator("input").fill("100");
await panelOf("Supply").locator("button:has-text('Supply')").click();
await waitSent(p, 1);
const mIface = new Interface(MORPHO_ABI);
let tx = decodeSent(chain.sent.at(-1)[0], mIface);
assert.equal(tx.name, "supply");
assert.deepEqual([...tx.args[0]].map(String), params.map(String));
assert.equal(tx.args[1], 100n * E18);
assert.equal(tx.args[3].toLowerCase(), ME);
assert.equal(toAlias(chain.sent.at(-1)[0]), BigInt(MORPHO));
ok("morpho: supply 100 TUSD is one wallet call of __evm_call(supply(market, 100e18, 0, you, 0x)) on Morpho");
await panelOf("Borrow").locator("input").fill("10");
await panelOf("Borrow").locator("button:has-text('Borrow')").click();
await waitSent(p, 2);
tx = decodeSent(chain.sent.at(-1)[0], mIface);
assert.equal(tx.name, "borrow");
assert.equal(tx.args[1], 10n * E18);
ok("morpho: borrow 10 TUSD");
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
const swap = p.locator(".aforms .apanel").filter({ has: p.locator("h2:text-is('Swap')") });
await swap.locator("input").first().fill("1");
await p.waitForSelector("text=quote");
await p.waitForFunction(() => [...document.querySelectorAll(".aforms input")].some((i) => i.value.startsWith("0.992")));
ok("uniswap: V4Quoter quote 0.997 TWETH and the minimum out with 0.5% slippage");
await swap.locator("button:has-text('Swap')").click();
await waitSent(p, 3);
const all = new Interface(["function approve(address,uint256) returns (bool)", "function approve(address,address,uint160,uint48)", "function execute(bytes,bytes[],uint256) payable",
  "function modifyLiquidities(bytes,uint256) payable"]);
const s1 = chain.sent.slice(sent0).map((c) => ({ to: toAlias(c[0]), tx: decodeSent(c[0], all) }));
assert.equal(s1[0].tx.signature, "approve(address,uint256)");
assert.equal(s1[0].to, BigInt(TUSD));
assert.equal(s1[0].tx.args[0].toLowerCase(), P2.toLowerCase());
assert.equal(s1[1].tx.signature, "approve(address,address,uint160,uint48)");
assert.equal(s1[1].tx.args[1].toLowerCase(), ROUTER.toLowerCase());
assert.equal(s1[2].tx.name, "execute");
assert.equal(s1[2].tx.args[0], "0x10");
const [acts] = coder.decode(["bytes", "bytes[]"], s1[2].tx.args[1][0]);
assert.deepEqual([...getBytes(acts)], [0x06, 0x0c, 0x0f]);
ok("uniswap: swap = TUSD.approve(Permit2), Permit2.approve(TUSD, router), router.execute(V4_SWAP: SWAP_EXACT_IN_SINGLE, SETTLE_ALL, TAKE_ALL)");

const liq = p.locator(".aforms .apanel").filter({ has: p.locator("h2:text-is('Add liquidity')") });
await liq.locator("input").nth(2).fill("1");
await liq.locator("input").nth(3).fill("1");
await p.waitForSelector("text=uses 1 TUSD");
const sent1 = chain.sent.length;
await liq.locator("button:has-text('Add liquidity')").click();
await waitSent(p, 8);
const s2 = chain.sent.slice(sent1).map((c) => decodeSent(c[0], all));
assert.equal(s2.length, 5);
assert.equal(s2[4].name, "modifyLiquidities");
const [macts] = coder.decode(["bytes", "bytes[]"], s2[4].args[0]);
assert.deepEqual([...getBytes(macts)], [0x02, 0x0d]);
ok("uniswap: add liquidity = two Permit2 approvals per token, then modifyLiquidities(MINT_POSITION, SETTLE_PAIR)");

await p.waitForSelector("td:has-text('#7')");
assert.match(await p.locator("tr:has-text('#7')").innerText(), /\[-600, 600\]/);
const sent2 = chain.sent.length;
await p.locator("tr:has-text('#7') button:has-text('Remove')").click();
await waitSent(p, 9);
const [racts] = coder.decode(["bytes", "bytes[]"], decodeSent(chain.sent[sent2][0], all).args[0]);
assert.deepEqual([...getBytes(racts)], [0x03, 0x11]);
ok("uniswap: position #7 from Transfer logs; removing 100% is BURN_POSITION, TAKE_PAIR");
await shot(p, "uniswap");
await p.close();
srv.close();

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
