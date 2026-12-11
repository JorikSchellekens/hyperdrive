// Browser tests of the Morpho app (/apps/morpho/ and the MetaMorpho vault
// page) against test/mockchain.mjs: Earn, Borrow, the market page, the vault
// page and the dashboard, with a test signer whose calls are decoded and
// checked. Each action must be exactly one wallet transaction with its
// approvals in order. playwright-core with the installed Chrome.
//
//   node test/morpho-e2e.mjs [site data dir] [--shots DIR]
//
// The data dir (default registry/site/sample-data) gives the site; the test
// adds the MetaMorpho vault entry when the data has none, and puts every
// Morpho address in mock registry state.
//
// Mock world: tUSD (18 decimals, a hyperdrive contract) and native STRK
// (linked at its low 160 bits); one market, STRK collateral, tUSD loan, LLTV
// 77%, oracle 1 STRK = 0.5 tUSD, 5% APR per second rate, 1,000,000 supplied
// and 500,000 borrowed, stored at the block's timestamp (no accrual); the
// account has 4,000 STRK collateral, 1,000 tUSD debt, 100 tUSD supplied; the
// vault (fee 10%) has 600,000 tUSD in the market and the account holds 250
// of its shares (1 share = 1 tUSD).

import { chromium } from "playwright-core";
import { snap, compactLayouts } from "./layout.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256 } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import * as F from "../src/felt.js";
import { META_ABI } from "../src/apps/morpho-data.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
const data = args.find((a) => !a.startsWith("--") && a !== shots) || join(SITE, "sample-data");
if (shots) mkdirSync(shots, { recursive: true });
const tmp = mkdtempSync(join(tmpdir(), "hd-morpho-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

// ---------------------------------------------------------------- site data and state

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = "0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0");
const HEAD = 19400000, NOW = 1765000000n;
const E18 = 10n ** 18n;
const addr = (k) => "0x" + k.toString(16).padStart(40, "0");
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const VSLUG = "metamorpho-steakhouse-usdc";

const index = JSON.parse(readFileSync(join(data, "index.json")));
const mockData = join(tmp, "data");
mkdirSync(join(mockData, "contracts"), { recursive: true });
const net = index.network;
index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true } };
for (const f of readdirSync(join(data, "contracts"))) copyFileSync(join(data, "contracts", f), join(mockData, "contracts", f));
// Morpho addresses come from registry state: drop any in the data.
for (const slug of ["morpho-blue", VSLUG]) {
  const p = join(mockData, "contracts", slug + ".json");
  if (existsSync(p)) {
    const d = JSON.parse(readFileSync(p));
    d.starknet = { ...(d.starknet || {}), address: null, alias: null };
    writeFileSync(p, JSON.stringify(d));
  }
}
if (!index.contracts.some((c) => c.slug === VSLUG)) {
  const m = index.contracts.find((c) => c.slug === "morpho-blue");
  index.contracts.push({ ...m, slug: VSLUG, name: "Steakhouse USDC", kind: "vault", starknet: { address: null } });
  writeFileSync(join(mockData, "contracts", VSLUG + ".json"), JSON.stringify({ slug: VSLUG, name: "Steakhouse USDC", protocol: "Morpho", kind: "vault",
    starknet: { network: net, address: null, alias: null }, abi: JSON.parse(new Interface(META_ABI).formatJson()) }));
} else {
  const p = join(mockData, "contracts", VSLUG + ".json");
  const d = JSON.parse(readFileSync(p));
  if (!d.abi) { d.abi = JSON.parse(new Interface(META_ABI).formatJson()); writeFileSync(p, JSON.stringify(d)); }
}
writeFileSync(join(mockData, "index.json"), JSON.stringify(index));

const TUSD = addr(0x1001n), ORACLE = addr(0x1003n), IRM = addr(0x1004n);
const MORPHO = addr(0x5001n), VAULT = addr(0x4001n), FAUCET = addr(0x3001n), MC = addr(0x6001n);
const stateDir = join(tmp, "state");
mkdirSync(stateDir);
const st = (k, a) => ({ address: sn(k), evm_address: a, deploy_block: HEAD - 1000 });
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "morpho-blue": st(0x5001n, MORPHO), [VSLUG]: st(0x4001n, VAULT), "faucet-tusd": st(0x3001n, FAUCET), "test-usd": st(0x1001n, TUSD), multicall3: st(0x6001n, MC),
} }));

// ---------------------------------------------------------------- mock chain

const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function totalSupply() view returns (uint256)", "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)"];
const allowances = new Map();
const allowKey = (t, s) => `${t.toLowerCase()}:${s.toLowerCase()}`;
chain.contract(sn(0x1001n), TUSD, handler(ERC20, {
  symbol: () => ["tUSD"], name: () => ["hyperdrive Test USD"], decimals: () => [18], balanceOf: () => [5000n * E18], totalSupply: () => [10n ** 9n * E18],
  allowance: ([, spender]) => [allowances.get(allowKey(TUSD, spender)) ?? 0n],
}, chain));
allowances.set(allowKey(TUSD, MORPHO), 50n * E18);
const NSTRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
const NSTRK = addr(NSTRK_SN & ((1n << 160n) - 1n));
const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));
chain.native(NSTRK_SN, NSTRK, {
  symbol: () => [shortStr("STRK")], name: () => [shortStr("Starknet Token")], decimals: () => [18n],
  balance_of: () => [1000n * E18, 0n], allowance: () => [0n, 0n], total_supply: () => [10n ** 9n * E18, 0n],
});

const MP = "(address,address,address,address,uint256)";
const params = [TUSD, NSTRK, ORACLE, IRM, 77n * 10n ** 16n];
const idle = [TUSD, addr(0n), addr(0n), addr(0n), 0n];
const idOf = (p) => keccak256(coder.encode(["address", "address", "address", "address", "uint256"], p));
const marketId = idOf(params), idleId = idOf(idle);
const SH = 10n ** 6n;
const MORPHO_ABI = [`function idToMarketParams(bytes32) view returns ${MP}`,
  "function market(bytes32) view returns (uint128,uint128,uint128,uint128,uint128,uint128)", "function position(bytes32,address) view returns (uint256,uint128,uint128)",
  `function supply(${MP},uint256,uint256,address,bytes)`, `function withdraw(${MP},uint256,uint256,address,address)`, `function borrow(${MP},uint256,uint256,address,address)`,
  `function repay(${MP},uint256,uint256,address,bytes)`, `function supplyCollateral(${MP},uint256,address,bytes)`, `function withdrawCollateral(${MP},uint256,address,address)`];
chain.contract(sn(0x5001n), MORPHO, handler(MORPHO_ABI, {
  idToMarketParams: ([id]) => (id === marketId ? params : id === idleId ? idle : [addr(0n), addr(0n), addr(0n), addr(0n), 0n]),
  market: ([id]) => (id === marketId ? [1000000n * E18, 1000000n * E18 * SH, 500000n * E18, 500000n * E18 * SH, NOW, 0n] : [0n, 0n, 0n, 0n, NOW, 0n]),
  position: ([id, user]) => (id !== marketId ? [0n, 0n, 0n] : user.toLowerCase() === VAULT ? [600000n * E18 * SH, 0n, 0n] : user.toLowerCase() === ME ? [100n * E18 * SH, 1000n * E18 * SH, 4000n * E18] : [0n, 0n, 0n]),
}, chain));
chain.contract(sn(0x1003n), ORACLE, handler(["function price() view returns (uint256)"], { price: () => [5n * 10n ** 35n] }, chain));
chain.contract(sn(0x1004n), IRM, handler([`function borrowRateView(${MP},(uint128,uint128,uint128,uint128,uint128,uint128)) view returns (uint256)`], { borrowRateView: () => [1585489599n] }, chain));
for (const p of [params, idle]) {
  chain.log(sn(0x5001n), [keccak256(Buffer.from(`CreateMarket(bytes32,${MP})`)), idOf(p)], coder.encode(["address", "address", "address", "address", "uint256"], p), HEAD - 50);
}
let vaultClosed = false;
const MAXCAP = (1n << 184n) - 1n;
chain.contract(sn(0x4001n), VAULT, handler(META_ABI, {
  name: () => ["hyperdrive Test USD Vault"], symbol: () => ["hdtUSD"], decimals: () => [18], asset: () => [TUSD],
  totalAssets: () => [600000n * E18], totalSupply: () => [600000n * E18], balanceOf: ([a]) => [a.toLowerCase() === ME ? 250n * E18 : 0n],
  convertToAssets: ([s]) => [s], maxDeposit: () => [vaultClosed ? 0n : 400000n * E18], maxWithdraw: ([a]) => [a.toLowerCase() === ME ? 250n * E18 : 0n],
  previewDeposit: ([a]) => [a], previewWithdraw: ([a]) => [a], fee: () => [E18 / 10n], curator: () => [ME], owner: () => [ME], guardian: () => [addr(0n)], timelock: () => [86400n],
  supplyQueueLength: () => [vaultClosed ? 0n : 2n], supplyQueue: ([i]) => [[marketId, idleId][Number(i)]], withdrawQueueLength: () => [2n], withdrawQueue: ([i]) => [[marketId, idleId][Number(i)]],
  config: ([id]) => [id === marketId ? 1000000n * E18 : MAXCAP, true, 0n], pendingCap: () => [0n, 0n],
}, chain));
// Multicall3: aggregate3 runs each sub-call on the mock contract at its
// target. A native token (no EVM code behind its alias) and a revert give
// success = false with empty data, as on chain; the page then reads those
// directly (morpho-batch.js).
const MC_ABI = ["function aggregate3((address target, bool allowFailure, bytes callData)[] calls) payable returns ((bool success, bytes returnData)[] returnData)"];
chain.contract(sn(0x6001n), MC, handler(MC_ABI, {
  aggregate3: ([calls]) => [calls.map(([target, , data]) => {
    const c = chain.bySn.get(chain.byAlias.get(BigInt(target)));
    if (!c || c.native) return [false, "0x"];
    try {
      return [true, c.handler(data)];
    } catch (e) {
      return [false, "0x"];
    }
  })],
}, chain));
const FAUCET_ABI = ["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)", "function cooldown(address) view returns (uint256)", "function claim()"];
let claimed = false;
chain.onExecute = (calls) => { if (calls.some((c) => BigInt(c.contract_address) === BigInt(sn(0x3001n)))) claimed = true; };
chain.contract(sn(0x3001n), FAUCET, handler(FAUCET_ABI, { token: () => [TUSD], amount: () => [1000n * E18], period: () => [86400n], cooldown: () => [claimed ? 82800n : 0n] }, chain));
// Block timestamps: the mock's blocks are at NOW.
const answer = chain.answer.bind(chain);
chain.answer = (m, p) => (m === "starknet_getBlockWithTxHashes" ? { ...answer(m, p), timestamp: Number(NOW) } : answer(m, p));

// ---------------------------------------------------------------- site and browser

const out = join(tmp, "site");
execFileSync("python3", [join(SITE, "build.py"), "--data", mockData, "--out", out, "--state", stateDir], { stdio: ["ignore", "ignore", "inherit"] });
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
let oks = 0;

async function page(path, width = 1440) {
  oks = 0; // each page has its own transaction list
  const pg = await browser.newPage({ viewport: { width, height: width < 600 ? 844 : 900 } });
  pg.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  pg.on("console", (m) => { if (m.type() === "error") errors.push(`${path}: ${m.text()}`); if (process.env.HD_DEBUG) console.error("console", m.text()); });
  await pg.route("http://mock.rpc/**", async (route) => {
    const body = JSON.parse(route.request().postData());
    const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
    await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
  });
  await pg.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
  await pg.addInitScript((account) => {
    window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: account, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
  }, ACCOUNT);
  await pg.goto(base + path);
  return pg;
}
const shot = async (pg, name) => { if (shots) await snap(pg, shots, name); };
async function connect(pg) {
  await pg.click("#app-wallet button:has-text('Connect wallet')");
  await pg.click("#app-wallet .wbtn.dev");
  await pg.waitForSelector("#app-wallet .dot.ok");
}
function decodeSent(call, iface) {
  assert.ok(call.entry_point === "__evm_call" || call.entry_point === "__evm_call_value", call.entry_point);
  const felts = call.calldata.map(BigInt);
  return iface.parseTransaction({ data: "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex") });
}
const toAlias = (call) => [...chain.byAlias].find(([, s]) => s === BigInt(call.contract_address))?.[0];
const mI = new Interface(MORPHO_ABI), vI = new Interface(META_ABI), eI = new Interface(ERC20);

/// Click the card's submit button; returns the one wallet transaction's calls.
async function submit(pg) {
  const k = chain.sent.length;
  await pg.click(".mcard .mbtn");
  await pg.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length >= k, ++oks, { timeout: 20000 });
  assert.equal(chain.sent.length, k + 1, "exactly one wallet transaction");
  await pg.waitForSelector(".mcard .mbtn");
  return chain.sent.at(-1);
}
const listed = (pg) => pg.locator(".txlist .tx").first().locator("ol.calls li").allInnerTexts();
const mode = (pg, m) => pg.click(`.mcard [data-mode='${m}']`);
const fill = (pg, i, v) => pg.locator(".mcard input").nth(i).fill(v);
const text = (pg, sel) => pg.locator(sel).first().innerText();

// ---------------------------------------------------------------- Earn

let p = await page("/apps/morpho/");
await p.waitForSelector(".mtable tbody tr:has-text('hyperdrive Test USD Vault')");
let row = await text(p, ".mtable tbody tr");
assert.match(row, /600,000 tUSD/);
assert.match(row, /500,000 tUSD/); // liquidity: the market's unborrowed assets cap the vault's 600,000
assert.match(row, /2\.31%/); // 5.13% borrow x 50% utilization x (1 - 10% vault fee)
assert.match(row, /STRK/);
assert.equal(await p.locator(".mnav a[aria-selected='true']").innerText(), "Earn");
ok("earn: vault row with total deposits, liquidity, collateral and APY 2.31% (IRM rate x utilization, less the 10% fee)");
await shot(p, "earn-desktop");
await compactLayouts(p, "earn-desktop");

// Faucet
// Disconnected, the page's one faucet card (apps.js, faucet.js) offers "Connect wallet to claim".
await p.locator("#faucet button:has-text('Connect wallet to claim')").waitFor();
const fbtn = p.locator("#faucet button:has-text('Get test tUSD')");
await connect(p);
await p.waitForSelector(".fstatus:has-text('You can claim now')");
let k = chain.sent.length;
await fbtn.click();
await p.waitForFunction(() => document.querySelectorAll(".txlist .pill.ok").length >= 1);
oks = 1;
assert.equal(chain.sent.length, k + 1);
assert.equal(toAlias(chain.sent.at(-1)[0]), BigInt(FAUCET));
await p.waitForSelector(".fstatus:has-text('Your next claim opens in 23 h')");
ok("faucet: \"Get test tUSD\" is one transaction, Faucet.claim(); then the cooldown shows");
await p.waitForSelector(".mtable tbody tr:has-text('250 tUSD')");
ok("earn: your deposit 250 tUSD once connected");

// ---------------------------------------------------------------- Borrow list and market page

await p.click(".mnav a[data-tab='borrow']");
await p.waitForSelector(".mtable tbody tr:has-text('STRK / tUSD')");
row = await text(p, ".mtable tbody tr");
for (const re of [/77%/, /1,000,000 tUSD/, /500,000 tUSD/, /50\.00%/, /2\.56%/, /5\.13%/, /borrowing/]) assert.match(row, re);
assert.equal(await p.locator(".mtable tbody tr").count(), 1, "the idle market is not a borrow market");
ok("borrow: market row: LLTV 77%, supplied, liquidity, utilization 50%, supply APY 2.56%, borrow APY 5.13%, your position tag");
await shot(p, "borrow-desktop");
await compactLayouts(p, "borrow-desktop");

await p.click(".mtable tbody tr:has-text('STRK / tUSD')");
await p.waitForSelector(".mcard");
const posText = await text(p, ".mmain .apanel");
for (const re of [/50\.00%/, /4,000 STRK/, /1,000 tUSD/, /1\.54/, /0\.3246/, /35\.0[67]%/]) assert.match(posText, re);
ok("market: LTV 50%, health factor 1.54, liquidation price 1 STRK = 0.3246 tUSD (35.06% below the oracle price)");
await shot(p, "market-desktop");
await compactLayouts(p, "market-desktop");

// Borrow mode: too much is refused before the wallet opens.
await fill(p, 1, "2000");
await p.waitForSelector(".mcard .note.err:has-text('above the LLTV')");
assert.ok(await p.locator(".mcard .mbtn").isDisabled());
ok("market: borrowing 2,000 more is refused in the page (LTV above LLTV), the button stays off");

await fill(p, 0, "10");
await fill(p, 1, "5");
await p.waitForSelector(".mcard .mbtn:has-text('Supply collateral and borrow')");
const prev = await text(p, ".mcard .mprev");
assert.match(prev, /4,010 STRK/);
assert.match(prev, /1,005 tUSD/);
let sent = await submit(p);
assert.equal(sent.length, 3);
assert.equal(sent[0].entry_point, "approve");
assert.equal(BigInt(sent[0].contract_address), NSTRK_SN);
assert.deepEqual(sent[0].calldata.map(BigInt), [BigInt(sn(0x5001n)), 10n * E18, 0n]);
let tx = decodeSent(sent[1], mI);
assert.equal(tx.name, "supplyCollateral");
assert.equal(tx.args[1], 10n * E18);
tx = decodeSent(sent[2], mI);
assert.equal(tx.name, "borrow");
assert.equal(tx.args[1], 5n * E18);
assert.equal(tx.args[3].toLowerCase(), ME);
assert.equal(tx.args[4].toLowerCase(), ME);
assert.deepEqual((await listed(p)).slice(1), ["Morpho.supplyCollateral(STRK/tUSD, 10 STRK, you, 0x)", "Morpho.borrow(STRK/tUSD, 5 tUSD, 0 shares, you, you)"]);
ok("market: supply 10 STRK collateral and borrow 5 tUSD is ONE transaction: STRK approve, supplyCollateral, borrow (preview 4,010 STRK, 1,005 tUSD)");

await mode(p, "repay");
await fill(p, 0, "10");
await fill(p, 1, "1");
await p.waitForSelector(".mcard .mbtn:has-text('Repay and withdraw collateral')");
sent = await submit(p);
assert.deepEqual(sent.map((c) => decodeSent(c, mI).name), ["repay", "withdrawCollateral"]);
assert.equal(decodeSent(sent[0], mI).args[1], 10n * E18);
assert.equal(decodeSent(sent[1], mI).args[1], E18);
ok("market: repay 10 tUSD (50 allowed: no approval) and withdraw 1 STRK is ONE transaction: repay, withdrawCollateral");

await p.waitForSelector(".mcard [data-mode='repay'][aria-selected='true']");
ok("market: the chosen action stays open after the page reloads the position");

await mode(p, "supply");
await fill(p, 0, "100");
sent = await submit(p);
assert.equal(sent.length, 2);
let d = decodeSent(sent[0], eI);
assert.equal(toAlias(sent[0]), BigInt(TUSD));
assert.equal(d.args[0].toLowerCase(), MORPHO);
assert.equal(d.args[1], 100n * E18);
assert.equal(decodeSent(sent[1], mI).name, "supply");
ok("market: supply 100 tUSD is ONE transaction: tUSD.approve(Morpho, 100), supply");

await mode(p, "withdraw");
await p.click(".mcard .mmax");
await p.waitForFunction(() => document.querySelector(".mcard input").value === "100");
sent = await submit(p);
tx = decodeSent(sent[0], mI);
assert.equal(tx.name, "withdraw");
assert.equal(tx.args[1], 0n);
assert.equal(tx.args[2], 100n * E18 * SH);
ok("market: withdraw Max (100 tUSD supplied) goes by shares: withdraw(market, 0, all shares, you, you)");
await p.close();

// ---------------------------------------------------------------- vault page

p = await page(`/apps/vault/${VSLUG}/`);
await p.waitForSelector(".mcard [data-mode='deposit']");
assert.match(await p.locator("h1").innerText(), /hyperdrive Test USD Vault/);
const vtext = await p.locator(".mpage").innerText();
for (const re of [/600,000 tUSD/, /2\.31%/, /10%/, /STRK \/ tUSD/, /100\.00%/, /1,000,000 tUSD/, /Idle tUSD/]) assert.match(vtext, re);
ok("vault page: opens on the vault: deposits, APY, fee, allocation 100% in STRK / tUSD with its cap, the idle market");
await connect(p);
await p.waitForSelector(".mmain .tiles > .tile:has-text('250 tUSD')");
await fill(p, 0, "100");
await p.waitForSelector(".mcard .mprev:has-text('100 hdtUSD')");
assert.match(await text(p, ".mcard .mprev"), /350 tUSD/);
sent = await submit(p);
assert.equal(sent.length, 2);
d = decodeSent(sent[0], eI);
assert.equal(toAlias(sent[0]), BigInt(TUSD));
assert.equal(d.args[0].toLowerCase(), VAULT);
assert.equal(d.args[1], 100n * E18);
tx = decodeSent(sent[1], vI);
assert.equal(tx.name, "deposit");
assert.deepEqual([tx.args[0], tx.args[1].toLowerCase()], [100n * E18, ME]);
ok("vault: deposit 100 tUSD is ONE transaction: tUSD.approve(vault, 100), deposit(100, you); preview 100 hdtUSD, deposit 250 -> 350");
await shot(p, "vault-desktop");
await compactLayouts(p, "vault-desktop");

await mode(p, "withdraw");
await fill(p, 0, "50");
sent = await submit(p);
tx = decodeSent(sent[0], vI);
assert.equal(tx.name, "withdraw");
assert.equal(tx.args[0], 50n * E18);
await mode(p, "withdraw");
await p.click(".mcard .mmax");
await p.waitForFunction(() => document.querySelector(".mcard input").value === "250");
sent = await submit(p);
tx = decodeSent(sent[0], vI);
assert.equal(tx.name, "redeem");
assert.equal(tx.args[0], 250n * E18);
ok("vault: withdraw 50 is withdraw(50, you, you); withdraw Max is redeem(all 250 shares)");
await p.close();

// ---------------------------------------------------------------- dashboard, and mobile

p = await page("/apps/morpho/#dashboard");
await p.waitForSelector(".estate:has-text('Connect a wallet')");
await connect(p);
await p.waitForSelector(".apanel h2:text-is('Borrow positions')");
const dash = await p.locator(".mpage").innerText();
for (const re of [/hyperdrive Test USD Vault/, /250 tUSD/, /4,000 STRK/, /1\.54/, /0\.3246/, /Market supply/, /100 tUSD/]) assert.match(dash, re);
ok("dashboard: vault deposit, borrow position with health factor and liquidation price, market supply");
await shot(p, "dashboard-desktop");
await compactLayouts(p, "dashboard-desktop");
await p.close();

for (const [path, name] of [["/apps/morpho/#earn", "earn"], [`/apps/morpho/#market/${marketId}`, "market"], [`/apps/vault/${VSLUG}/`, "vault"]]) {
  p = await page(path, 390);
  await p.waitForSelector(name === "earn" ? ".mtable tbody tr" : ".mcard");
  await connect(p);
  await p.waitForTimeout(300);
  const over = await p.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
  const wide = over <= 0 ? "" : await p.evaluate(() => [...document.querySelectorAll("main *")].filter((e) => e.getBoundingClientRect().right > window.innerWidth + 1 && e.parentElement.getBoundingClientRect().right <= window.innerWidth + 1)
    .slice(0, 6).map((e) => `${e.tagName.toLowerCase()}.${e.className?.baseVal ?? e.className} ${Math.round(e.getBoundingClientRect().width)}`).join(", "));
  assert.ok(over <= 0, `${name} at 390 px overflows by ${over} px: ${wide}`);
  await shot(p, `${name}-mobile`);
  await p.close();
}
ok("mobile (390 px): earn, market and vault pages fit the width");

// ---------------------------------------------------------------- batched reads

{
  const RPC = [];
  p = await page("/apps/morpho/#earn");
  p.on("request", (r) => { if (r.url().startsWith("http://mock.rpc")) RPC.push(r.postData()); });
  const c0 = chain.calls.length;
  await p.reload();
  await p.waitForSelector(".mtable tbody tr:has-text('hyperdrive Test USD Vault')");
  await p.waitForTimeout(200);
  const mine = chain.calls.slice(c0);
  const agg = mine.filter((c) => c.to === BigInt(MC)).length;
  const direct = mine.filter((c) => c.to !== BigInt(MC) && c.to !== BigInt(NSTRK)).length;
  const calls = RPC.filter((b) => b.includes("starknet_call")).length;
  assert.ok(agg >= 3, `Earn reads go through Multicall3.aggregate3 (${agg} batches)`);
  const morphoDirect = mine.filter((c) => [MORPHO, VAULT, ORACLE, IRM].map(BigInt).includes(c.to)).length;
  assert.equal(morphoDirect, 0, "no Morpho, vault, oracle or IRM read outside a batch");
  ok(`earn: every Morpho, vault, oracle and IRM read goes through Multicall3 (${agg} aggregate3 calls); ${direct} direct EVM calls (faucet panel) and ${calls} starknet_call requests in all`);
  await p.close();
}

// ---------------------------------------------------------------- empty input, closed vault

p = await page(`/apps/morpho/#market/${marketId}`);
await connect(p);
await p.waitForSelector(".mcard .mbtn:has-text('Enter an amount')");
assert.ok(await p.locator(".mcard .mbtn").isDisabled());
assert.equal(await p.locator(".mcard .mwhy").innerText(), "");
await fill(p, 1, "abc");
await p.waitForSelector(".mcard .mwhy:has-text('Enter a number')");
ok("market: an empty card says \"Enter an amount\" on the off button; text that is not a number says why");
await p.close();

vaultClosed = true;
p = await page(`/apps/vault/${VSLUG}/`);
await connect(p);
await p.waitForSelector(".mcard .mbtn:has-text('Deposits not open yet')");
assert.ok(await p.locator(".mcard .mbtn").isDisabled());
assert.equal(await p.locator(".mnotice").count(), 1);
assert.match(await p.locator(".mnotice").innerText(), /not open yet: the curator has not put a market in the supply queue\. Market allocation lists/);
await fill(p, 0, "5");
await p.waitForTimeout(200);
assert.equal(await p.locator(".mcard .mwhy").innerText(), "", "the reason shows once, in the notice");
assert.equal((await p.locator(".mpage").innerText()).match(/not open yet/g).length, 2, "notice and button only");
ok("vault: deposits not open: one notice that says why, the button says \"Deposits not open yet\" and stays off");
await p.close();
vaultClosed = false;

// ---------------------------------------------------------------- desktop layout (1440 px)

{
  p = await page("/apps/morpho/#borrow");
  await p.waitForSelector(".mtable tbody tr");
  const L = await p.evaluate(() => {
    const r = (s) => document.querySelector(s)?.getBoundingClientRect();
    return {
      nav: r(".mnav"), h2: r(".mtitle h2"), table: r(".mtable"), view: r(".mview"),
      over: document.documentElement.scrollWidth - window.innerWidth,
      finderOpen: document.querySelector("details.mfinder")?.open,
      marks: document.querySelectorAll(".mtable .tico, .mtable svg").length,
    };
  });
  assert.ok(L.h2.top - L.nav.bottom >= 20, `title sits ${L.h2.top - L.nav.bottom} px under the tabs`);
  assert.ok(L.table.right <= L.view.right + 1 && L.over <= 0, "the markets table fits");
  assert.equal(L.finderOpen, false, "open-by-id is a closed disclosure");
  assert.ok(L.marks >= 1, "token marks in the table");
  await p.close();

  p = await page(`/apps/morpho/#market/${marketId}`);
  await connect(p);
  await p.waitForSelector(".mcard .mbtn");
  const M = await p.evaluate(() => {
    const r = (s) => document.querySelector(s)?.getBoundingClientRect();
    const dt = getComputedStyle(document.querySelector(".tiles .tile .k"));
    return { main: r(".mmain"), card: r(".mcard"), field: r(".mcard .mfield"), pill: r(".mcard .mpill"), max: r(".mcard .mmax"),
      font: dt.fontFamily, upper: dt.textTransform, over: document.documentElement.scrollWidth - window.innerWidth, mark: !!document.querySelector(".mhrow .tpair, .mhrow svg") };
  });
  assert.ok(M.card.left >= M.main.right + 20, "the action card sits beside the position");
  assert.ok(M.card.width >= 320 && M.card.width <= 402, `card width ${M.card.width}`);
  assert.ok(M.card.top < 900, "the action card starts in the first screen");
  assert.ok(M.pill.right <= M.field.right && M.max.right <= M.field.right, "token pill and Max inside the amount box");
  assert.ok(!/mono/i.test(M.font) && M.upper === "none", `tile labels are sans, sentence case (${M.font}, ${M.upper})`);
  assert.ok(M.mark, "pair marks in the market title");
  assert.ok(M.over <= 0);
  await p.close();
}
ok("desktop 1440: title spacing under the tabs, markets table fits, open-by-id folded, market card beside the position, amount box with pill and Max, sans tile labels");

srv.close();
await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
