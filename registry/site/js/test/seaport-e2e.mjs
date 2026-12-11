// Browser test of /apps/seaport/ against test/mockchain.mjs (playwright-core
// with the installed Chrome; nothing talks to a network).
//
//   node test/seaport-e2e.mjs [site data dir] [--shots DIR]
//
// Builds the site from the data dir (default registry/site/sample-data) with
// a registry state that deploys Seaport, tUSD and its faucet, the ENS
// registrar, NameWrapper and registrar controller, and the v4
// PositionManager at mock addresses. The mock Seaport keeps an order book:
// validate, fulfillBasicOrder, fulfillOrder, cancel and incrementCounter
// sent by the test signer change it and emit Seaport's events, so each flow
// is checked end to end: the calls of the one wallet transaction, then what
// the page shows after it re-reads the logs.

import { chromium } from "playwright-core";
import { snap, compactLayouts } from "./layout.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, toUtf8Bytes, getAddress, id as topicOf, zeroPadValue, toBeHex, MaxUint256 } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import * as F from "../src/felt.js";
import { SEL } from "../src/eip1193.js";
import { SEAPORT_ABI, ITEM, plainParams } from "../src/apps/seaport-orders.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
const data = args.find((a, i) => !a.startsWith("--") && args[i - 1] !== "--shots") || join(SITE, "sample-data");
const tmp = mkdtempSync(join(tmpdir(), "hd-seaport-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);
if (shots) mkdirSync(shots, { recursive: true });

// ---------------------------------------------------------------- chain

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = getAddress("0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0"));
const HEAD = 500000;
const NOW = 1765000000n; // the mock's block timestamp
const chain = new MockChain({ registry: REG, head: HEAD });
// HdRegistry: account_of answers for the EVM addresses in `receiving` (they
// used "Enable receiving from contracts"); register_account adds the sender.
// The value token is off until the native STRK purchase below.
const receiving = new Set();
let valueToken = 0n;
chain.onRegistry = (sel, cd) => {
  if (BigInt(sel) === BigInt(F.snSelector("account_of"))) { const a = cd[0] | (cd[1] << 128n); return [receiving.has(a) ? (0x5n << 200n) | a : 0n]; }
  if (BigInt(sel) === BigInt(SEL.valueToken) && valueToken) return [valueToken];
};

chain.account = ACCOUNT;
const addr = (k) => getAddress("0x" + k.toString(16).padStart(40, "0"));
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const SELLER = addr(0xa11cen), BIDDER = addr(0xb1d0en);
const [SEAPORT, TUSD, FAUCET, REGISTRAR, WRAPPER, CONTROLLER, POSM] = [0x5ea0n, 0x7d5dn, 0xfa0cn, 0xe115n, 0xe1f0n, 0xe1c0n, 0x4a11n].map(addr);
const SN = { [SEAPORT]: sn(0x5ea0n), [TUSD]: sn(0x7d5dn), [FAUCET]: sn(0xfa0cn), [REGISTRAR]: sn(0xe115n), [WRAPPER]: sn(0xe1f0n), [CONTROLLER]: sn(0xe1c0n), [POSM]: sn(0x4a11n) };
const E18 = 10n ** 18n;

// NFTs. Registrar ids are keccak(label); wrapper ids are namehashes.
const labelId = (l) => BigInt(keccak256(toUtf8Bytes(l)));
const namehash = (name) => name.split(".").reverse().reduce((node, l) => keccak256(coder.encode(["bytes32", "bytes32"], [node, keccak256(toUtf8Bytes(l))])), "0x" + "00".repeat(32));
const ALICE = labelId("alice"), BOB = labelId("bob"), DAVE = BigInt(namehash("dave.eth"));
const owners = new Map([[`r:${ALICE}`, ME], [`r:${BOB}`, SELLER], ["p:9", SELLER], ["p:11", SELLER], ["p:7", ME]]);
const approvals = new Set([`${REGISTRAR}:${SELLER}`, `${POSM}:${SELLER}`, `${WRAPPER}:${SELLER}`]);
const tusdAllow = new Map([[BIDDER, 100n * E18]]);

const NFT_ABI = ["function name() view returns (string)", "function symbol() view returns (string)", "function supportsInterface(bytes4) view returns (bool)",
  "function ownerOf(uint256) view returns (address)", "function balanceOf(address,uint256) view returns (uint256)", "function isApprovedForAll(address,address) view returns (bool)",
  "function nameExpires(uint256) view returns (uint256)", "function names(bytes32) view returns (bytes)", "function getData(uint256) view returns (address,uint32,uint64)",
  "function getPoolAndPositionInfo(uint256) view returns ((address,address,uint24,int24,address),uint256)", "function getPositionLiquidity(uint256) view returns (uint128)",
  "function setApprovalForAll(address,bool)"];
const nft = (key, self, extra) => handler(NFT_ABI, {
  isApprovedForAll: ([o]) => [approvals.has(`${self}:${getAddress(o)}`)],
  ownerOf: ([i]) => (owners.has(`${key}:${i}`) ? [owners.get(`${key}:${i}`)] : { revert: "0x" }),
  ...extra,
}, chain);
chain.contract(SN[REGISTRAR], REGISTRAR, nft("r", REGISTRAR, { name: () => [""], supportsInterface: ([s]) => [s === "0x80ac58cd"], nameExpires: () => [NOW + 86400n * 365n] }));
chain.contract(SN[POSM], POSM, nft("p", POSM, {
  name: () => ["Uniswap v4 Positions NFT"], supportsInterface: ([s]) => [s === "0x80ac58cd"],
  getPoolAndPositionInfo: () => [[addr(0n), TUSD, 3000, 60, addr(0n)], (BigInt(600) << 32n) | (BigInt(0x1000000 - 600) << 8n)], getPositionLiquidity: () => [10n ** 20n],
}));
const dns = (name) => "0x" + name.split(".").map((l) => l.length.toString(16).padStart(2, "0") + Buffer.from(l).toString("hex")).join("") + "00";
chain.contract(SN[WRAPPER], WRAPPER, nft("w", WRAPPER, {
  name: () => ["NameWrapper"], supportsInterface: ([s]) => [s === "0xd9b67a26"],
  balanceOf: ([who, i]) => [getAddress(who) === SELLER && i === DAVE ? 1n : 0n], names: ([node]) => [BigInt(node) === DAVE ? dns("dave.eth") : "0x"],
  getData: () => [SELLER, 0, NOW + 86400n * 300n],
}));
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)",
  "function totalSupply() view returns (uint256)", "function allowance(address,address) view returns (uint256)", "function approve(address,uint256) returns (bool)"];
chain.contract(SN[TUSD], TUSD, handler(ERC20, {
  symbol: () => ["tUSD"], name: () => ["hyperdrive Test USD"], decimals: () => [18], totalSupply: () => [10n ** 9n * E18],
  balanceOf: ([who]) => [getAddress(who) === ME ? 1000n * E18 : getAddress(who) === BIDDER ? 50n * E18 : 0n],
  allowance: ([o]) => [tusdAllow.get(getAddress(o)) ?? 0n],
}, chain));
chain.contract(SN[FAUCET], FAUCET, handler(["function token() view returns (address)", "function amount() view returns (uint256)", "function period() view returns (uint256)", "function cooldown(address) view returns (uint256)"],
  { token: () => [TUSD], amount: () => [1000n * E18], period: () => [86400n], cooldown: () => [0n] }, chain));
chain.contract(SN[CONTROLLER], CONTROLLER, handler(["function owner() view returns (address)"], {}, chain));
const T_NAME_REGISTERED = topicOf("NameRegistered(string,bytes32,address,uint256,uint256,uint256)");
for (const [l, o] of [["alice", ME], ["bob", SELLER]]) {
  chain.log(SN[CONTROLLER], [T_NAME_REGISTERED, toBeHex(labelId(l), 32), zeroPadValue(o, 32)], coder.encode(["string", "uint256", "uint256", "uint256"], [l, 0n, 0n, NOW + 86400n * 365n]), HEAD - 900);
  chain.log(SN[REGISTRAR], [topicOf("Transfer(address,address,uint256)"), zeroPadValue(addr(0n), 32), zeroPadValue(o, 32), toBeHex(labelId(l), 32)], "0x", HEAD - 900);
}
chain.log(SN[POSM], [topicOf("Transfer(address,address,uint256)"), zeroPadValue(addr(0n), 32), zeroPadValue(ME, 32), toBeHex(7n, 32)], "0x", HEAD - 800);

// The mock Seaport: orders by hash, statuses, counters; its events.
const sp = new Interface(SEAPORT_ABI);
const book = new Map(); // hash -> { params, validated, cancelled, filled }
const counters = new Map();
const PARAMS_T = sp.getEvent("OrderValidated").inputs[1];
const hashOf = (p) => keccak256(coder.encode([PARAMS_T], [p]));
const emit = (name, values) => {
  const l = sp.encodeEventLog(name, values);
  chain.log(SN[SEAPORT], l.topics, l.data, chain.head);
};
const validate = (p) => {
  const h = hashOf(p);
  book.set(h, { params: p, validated: true, cancelled: false, filled: false });
  emit("OrderValidated", [h, p]);
  return h;
};
chain.contract(SN[SEAPORT], SEAPORT, handler(SEAPORT_ABI.filter((x) => x.startsWith("function")), {
  getOrderStatus: ([h]) => {
    const o = book.get(h);
    return o ? [o.validated, o.cancelled, o.filled ? 1n : 0n, o.filled ? 1n : 0n] : [false, false, 0n, 0n];
  },
  getCounter: ([who]) => [counters.get(getAddress(who)) ?? 0n],
}, chain));

const item = (t, token, id, amt) => ({ itemType: t, token, identifierOrCriteria: id, startAmount: amt, endAmount: amt });
const base = { zone: addr(0n), orderType: 0, startTime: NOW - 3600n, endTime: NOW + 86400n * 5n, zoneHash: "0x" + "00".repeat(32), conduitKey: "0x" + "00".repeat(32), totalOriginalConsiderationItems: 1n };
const L_BOB = validate({ ...base, offerer: SELLER, salt: 1n, offer: [item(ITEM.ERC721, REGISTRAR, BOB, 1n)], consideration: [{ ...item(ITEM.ERC20, TUSD, 0n, 25n * E18), recipient: SELLER }] });
const L_POS = validate({ ...base, offerer: SELLER, salt: 2n, offer: [item(ITEM.ERC721, POSM, 9n, 1n)], consideration: [{ ...item(ITEM.ERC20, TUSD, 0n, 5n * E18), recipient: SELLER }] });
validate({ ...base, offerer: SELLER, salt: 3n, offer: [item(ITEM.ERC1155, WRAPPER, DAVE, 1n)], consideration: [{ ...item(ITEM.NATIVE, addr(0n), 0n, 2n * E18), recipient: SELLER }] });
const O_ALICE = validate({ ...base, offerer: BIDDER, salt: 4n, offer: [item(ITEM.ERC20, TUSD, 0n, 10n * E18)], consideration: [{ ...item(ITEM.ERC721, REGISTRAR, ALICE, 1n), recipient: BIDDER }] });

/// The EVM calls of one wallet transaction: [{ to, tx }] (tx parsed by iface, or null).
const ALL = new Interface([...SEAPORT_ABI, "function approve(address,uint256) returns (bool)", "function setApprovalForAll(address,bool)"]);
const toAlias = (c) => [...chain.byAlias].find(([, s]) => s === BigInt(c.contract_address))?.[0];
function decode(calls) {
  return calls.map((c) => {
    const felts = c.calldata.map(BigInt);
    const data = "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
    return { to: getAddress(toBeHex(toAlias(c), 20)), entry: c.entry_point, tx: ALL.parseTransaction({ data }) };
  });
}
const plain = (r) => JSON.parse(JSON.stringify(r, (k, v) => (typeof v === "bigint" ? v.toString() : v)));
const findOrder = (pred) => [...book].find(([, o]) => pred(o.params));
// Apply a sent transaction to the mock state, as Seaport would.
chain.onExecute = (calls) => {
  if (calls.some((c) => BigInt(c.contract_address) === BigInt(REG) && c.entry_point === "register_account")) receiving.add(BigInt(ME));
  for (const { to, tx } of decode(calls.filter((c) => c.entry_point === "__evm_call" || c.entry_point === "__evm_call_value"))) {
    if (to === TUSD && tx.name === "approve") tusdAllow.set(ME, tx.args[1]);
    if (tx.name === "setApprovalForAll") approvals.add(`${to}:${ME}`);
    if (to !== SEAPORT) continue;
    if (tx.name === "validate") {
      const p = plainParams(tx.args[0][0].parameters);
      const h = hashOf(p);
      book.set(h, { params: p, validated: true, cancelled: false, filled: false });
      emit("OrderValidated", [h, tx.args[0][0].parameters]);
    } else if (tx.name === "fulfillBasicOrder" || tx.name === "fulfillOrder") {
      const salt = tx.name === "fulfillBasicOrder" ? tx.args[0].salt : tx.args[0].parameters.salt;
      const [h, o] = findOrder((p) => BigInt(p.salt) === BigInt(salt));
      // The STRK purchase is only checked as sent: the listing stays open for the views below.
      if (o.params.consideration[0].itemType === ITEM.NATIVE) continue;
      o.filled = true;
      const p = o.params;
      const nftIn = p.offer[0].itemType === ITEM.ERC721 ? p.offer[0] : p.consideration[0];
      const key = { [REGISTRAR]: "r", [POSM]: "p" }[getAddress(nftIn.token)];
      const sale = p.offer[0].itemType === ITEM.ERC721;
      const [from, to] = sale ? [getAddress(p.offerer), ME] : [ME, getAddress(p.offerer)];
      owners.set(`${key}:${nftIn.identifierOrCriteria}`, to);
      chain.log(SN[getAddress(nftIn.token)], [topicOf("Transfer(address,address,uint256)"), zeroPadValue(from, 32), zeroPadValue(to, 32), toBeHex(nftIn.identifierOrCriteria, 32)], "0x", chain.head);
      // The buyer's tUSD allowance is spent.
      if (sale && p.consideration[0].itemType === ITEM.ERC20) tusdAllow.set(ME, (tusdAllow.get(ME) ?? 0n) - p.consideration[0].startAmount);
      emit("OrderFulfilled", [h, p.offerer, p.zone, ME,
        p.offer.map((i) => [i.itemType, i.token, i.identifierOrCriteria, i.startAmount]),
        p.consideration.map((i) => [i.itemType, i.token, i.identifierOrCriteria, i.startAmount, i.recipient])]);
    } else if (tx.name === "cancel") {
      for (const c of tx.args[0]) {
        const [h, o] = findOrder((p) => BigInt(p.salt) === BigInt(c.salt));
        o.cancelled = true;
        emit("OrderCancelled", [h, c.offerer, c.zone]);
      }
    }
  }
};

// ---------------------------------------------------------------- site

const mockData = join(tmp, "mockdata");
mkdirSync(join(mockData, "contracts"), { recursive: true });
const index = JSON.parse(readFileSync(join(data, "index.json")));
const net = index.network;
index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true } };
writeFileSync(join(mockData, "index.json"), JSON.stringify(index));
for (const f of readdirSync(join(data, "contracts"))) copyFileSync(join(data, "contracts", f), join(mockData, "contracts", f));
const stateDir = join(tmp, "state");
mkdirSync(stateDir);
const st = (a) => ({ address: SN[a], evm_address: a, deploy_block: HEAD - 1000 });
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "seaport-1-6": st(SEAPORT), "test-usd": st(TUSD), "faucet-tusd": st(FAUCET), "ens-base-registrar": st(REGISTRAR), "ens-name-wrapper": st(WRAPPER),
  "ens-eth-registrar-controller": st(CONTROLLER), "uniswap-v4-position-manager": st(POSM),
} }));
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
const BASE = `http://127.0.0.1:${srv.address().port}`;

const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
async function open(path, viewport = { width: 1440, height: 900 }) {
  const page = await browser.newPage({ viewport });
  page.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  page.on("console", (m) => { if (m.type() === "error") errors.push(`${path}: ${m.text()}`); if (process.env.HD_DEBUG) console.error("console", m.type(), m.text()); });
  await page.route("http://mock.rpc/**", async (route) => {
    const body = JSON.parse(route.request().postData());
    const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
    await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
  });
  await page.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
  await page.addInitScript((account) => {
    window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: account, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
  }, ACCOUNT);
  await page.goto(BASE + path);
  return page;
}
const shot = async (page, name) => { if (shots) await snap(page, shots, name); };
async function connect(page) {
  await page.click("#app-wallet button:has-text('Connect wallet')");
  await page.click("#app-wallet .wbtn.dev");
  await page.waitForSelector("#app-wallet .dot.ok");
}
/// Click, then wait for exactly one more wallet transaction that succeeds; its decoded calls.
async function oneTx(page, click) {
  const before = chain.sent.length;
  const oks = await page.locator(".txlist .pill.ok").count();
  await click();
  // Succeeded, and the page has re-read the order book.
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length > k && document.getElementById("app-main").getAttribute("aria-busy") === "false", oks, { timeout: 20000 });
  assert.equal(chain.sent.length, before + 1, "exactly one wallet transaction");
  return decode(chain.sent.at(-1));
}
const listed = (page) => page.locator(".txlist .tx").first().locator("ol.calls li").allInnerTexts();

// ---------------------------------------------------------------- explore

let p = await open("/apps/");
assert.match(await p.locator("main").innerText(), /NFT marketplace/);
assert.equal(await p.locator("a[href='/apps/seaport/']").count(), 1);
ok("/apps/ lists the Seaport NFT marketplace");
await p.close();

p = await open("/apps/seaport/");
await p.waitForSelector(".sp-card:has-text('bob.eth')");
const stats = await p.locator(".sp-stats").innerText();
assert.match(stats, /Listed\s+3/);
assert.match(stats, /Floor price\s+5 tUSD, 2 STRK/);
assert.match(stats, /Open offers\s+1/);
assert.match(stats, /Best offer\s+10 tUSD/);
assert.doesNotMatch(stats, /Sales|Volume/);
ok("explore: stats from the order book (3 listed, floor per currency, 1 offer); zero counters hidden");
const cols = await p.locator(".apanel:has(h2:text-is('Collections')) tbody tr").allInnerTexts();
assert.equal(cols.length, 3);
assert.match(cols.find((r) => /ENS \.eth names/.test(r)), /ERC721\s+1\s+25 tUSD\s+10 tUSD/);
ok("explore: collections table with listed count, floor and best offer per collection");
const cards = await p.locator(".sp-card").allInnerTexts();
assert.equal(cards.length, 3);
assert.match(cards[0], /STRK \/ tUSD #9[\s\S]*5 tUSD/);
assert.match(cards[2], /dave\.eth[\s\S]*2 STRK/);
assert.match(cards.join("\n"), /bob\.eth[\s\S]*25 tUSD/);
assert.match(cards.join("\n"), /dave\.eth[\s\S]*2 STRK/);
ok("explore: listing cards sorted by price, names from NameRegistered logs and NameWrapper.names, v4 pools from getPoolAndPositionInfo");
// The drawn cards: an ENS name card with its expiry, a v4 range card with the position's range.
assert.match(await p.locator(".sp-card:has-text('bob.eth') svg").innerHTML(), /ens-96\.webp[\s\S]*bob\.eth[\s\S]*Expires \d{4}-\d\d-\d\d/);
assert.match(await p.locator(".sp-card:has-text('#9') svg").innerHTML(), /uniswap-96\.webp[\s\S]*STRK \/ tUSD[\s\S]*0\.30% fee · Custom range/);
// Desktop layout at 1440: the three cards on one row, the stat tiles on one row.
const boxes = await p.locator(".sp-card").evaluateAll((els) => els.map((e) => e.getBoundingClientRect()).map((r) => ({ x: r.x, y: r.y, w: r.width })));
assert.equal(new Set(boxes.map((b) => Math.round(b.y))).size, 1, "listing cards on one row at 1440 px");
assert.ok(boxes.every((b) => b.w >= 180 && b.w <= 260), `card widths ${boxes.map((b) => b.w)}`);
assert.equal(new Set(await p.locator(".sp-stats .tile").evaluateAll((els) => els.map((e) => Math.round(e.getBoundingClientRect().y)))).size, 1, "stat tiles on one row");
ok("explore (1440 px): drawn ENS name and v4 range cards, cards and stats on one row each");
await shot(p, "explore-desktop");
await compactLayouts(p, "explore-desktop");

// ---------------------------------------------------------------- item page, disconnected

await p.click(".sp-card:has-text('#9')");
await p.waitForSelector("h2.sp-title:has-text('#9')");
await p.waitForSelector(".sp-box button:text-is('Connect wallet to buy')");
await p.waitForSelector(".sp-box button:text-is('Connect wallet to make an offer')");
const det = await p.locator(".sp-details").innerText();
assert.match(det, /Price range\s+0\.9418 to 1\.062 tUSD per STRK/);
assert.match(det, /Fee tier\s+0\.30%/);
assert.ok(!(await p.locator(".sp-details details.sp-raw").evaluate((d) => d.open)), "raw values closed");
assert.match(await p.locator(".sp-details details.sp-raw").innerText({ timeout: 2000 }).catch(() => ""), /Token id and raw values/);
// Image left, price box right, side by side.
const [lb, rb] = await Promise.all([p.locator(".sp-left").boundingBox(), p.locator(".sp-right").boundingBox()]);
assert.ok(rb.x >= lb.x + lb.width && Math.abs(rb.y - lb.y) < 4, "item page: two columns at 1440 px");
ok("item (disconnected, 1440 px): image and price box side by side, connect buttons in place of Buy and Make offer, price range in words, raw values under a disclosure");
await shot(p, "item-disconnected-desktop");
await compactLayouts(p, "item-disconnected-desktop");
await p.evaluate(() => { location.hash = "#/"; });
await p.waitForSelector(".sp-card:has-text('bob.eth')");

// ---------------------------------------------------------------- buy (fulfillBasicOrder)

await connect(p);
await p.click(".sp-card:has-text('bob.eth')");
await p.waitForSelector("h2.sp-title:text-is('bob.eth')");
assert.match(await p.locator(".sp-box").first().innerText(), /25 tUSD/);
assert.match(await p.locator(".sp-details details.sp-raw").innerHTML(), /label hash \(token id\)/);
await shot(p, "item-desktop");
await compactLayouts(p, "item-desktop");
// Buying asks for a confirmation first (a purchase cannot be undone).
const buyNow = async () => {
  await p.click(".sp-box button:text-is('Buy now')");
  await p.waitForSelector("dialog.hdconfirm[open]");
  assert.match(await p.locator("dialog.hdconfirm").innerText(), /cannot be undone/);
  await p.click("dialog.hdconfirm button.primary");
};
let d = await oneTx(p, buyNow);
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[TUSD, "approve"], [SEAPORT, "fulfillBasicOrder"]]);
assert.equal(d[0].tx.args[0], SEAPORT);
assert.equal(d[0].tx.args[1], 25n * E18);
const bp = d[1].tx.args[0];
assert.equal(bp.basicOrderType, 8n);
assert.equal(bp.offerer, SELLER);
assert.equal(bp.offerToken, REGISTRAR);
assert.equal(bp.offerIdentifier, BOB);
assert.equal(bp.considerationToken, TUSD);
assert.equal(bp.considerationAmount, 25n * E18);
assert.equal(bp.signature, "0x");
assert.deepEqual(await listed(p), ["tUSD.approve(Seaport, 25 tUSD)", "Seaport.fulfillBasicOrder(bob.eth, 25 tUSD)"]);
await p.waitForSelector(".sp-box h3:text-is('Not listed')");
assert.match(await p.locator(".sp-item").innerText(), /Owned by you/);
assert.match(await p.locator(".apanel:has(h2:text-is('Item activity'))").innerText(), /Sale[\s\S]*25 tUSD/);
ok("buy now: ONE transaction tUSD.approve(Seaport, 25) + fulfillBasicOrder(ERC20_TO_ERC721, empty signature); then owned by you, a Sale in item activity");

// ---------------------------------------------------------------- buy (fallback to fulfillOrder)

const BASIC_SEL = sp.getFunction("fulfillBasicOrder").selector;
chain.onEstimate = (inv) => {
  // The invoke's calldata holds each call's EVM bytes; the basic path "reverts" in simulation.
  const hex = inv.calldata.map((x) => BigInt(x).toString(16).padStart(32, "0")).join("");
  if (hex.includes(BASIC_SEL.slice(2))) throw chain.revert(sp.encodeErrorResult("InvalidBasicOrderParameterEncoding", []));
};
await p.evaluate((h) => { location.hash = h; }, `#/item/${POSM}/9`);
await p.waitForSelector("h2.sp-title:has-text('#9')");
d = await oneTx(p, buyNow);
assert.deepEqual(d.map((c) => c.tx.name), ["approve", "fulfillOrder"]);
const fo = d[1].tx.args[0].parameters;
assert.equal(fo.offerer, SELLER);
assert.equal(fo.salt, 2n);
assert.equal(d[1].tx.args[0].signature, "0x");
assert.equal(d[1].tx.args[1], "0x" + "00".repeat(32));
chain.onEstimate = null;
ok("buy now: when fulfillBasicOrder reverts in simulation, the transaction uses fulfillOrder(order, empty signature, conduit key 0)");

// ---------------------------------------------------------------- native STRK listing

await p.evaluate((h) => { location.hash = h; }, `#/item/${WRAPPER}/${DAVE}`);
await p.waitForSelector("h2.sp-title:text-is('dave.eth')");
const box = await p.locator(".sp-box").first().innerText();
assert.match(box, /2 STRK/);
assert.match(box, /has not turned on "Enable receiving from contracts"/);
assert.equal(await p.locator(".sp-box button:text-is('Buy now')").count(), 0);
assert.match(await p.locator(".apanel:has(h2:text-is('Listings'))").innerText(), /Off: seller cannot receive STRK/);
ok("STRK listing (ERC1155 dave.eth) by a seller who cannot receive native STRK: price shown, Buy now off with the reason");

// The seller turns receiving on: the listing can be bought with native STRK.
receiving.add(BigInt(SELLER));
valueToken = 0x4718n;
await p.reload();
await connect(p);
await p.waitForSelector("h2.sp-title:text-is('dave.eth')");
await p.waitForSelector(".sp-box button:text-is('Buy now')");
{
  const before = chain.sent.length;
  const oks = await p.locator(".txlist .pill.ok").count();
  await buyNow();
  await p.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length > k, oks, { timeout: 20000 });
  assert.equal(chain.sent.length, before + 1, "exactly one wallet transaction");
  const calls = chain.sent.at(-1);
  assert.deepEqual(calls.map((c) => c.entry_point), ["approve", "__evm_call_value"]);
  const felts = calls[1].calldata.map(BigInt);
  const tx = ALL.parseTransaction({ data: "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex") });
  assert.ok(["fulfillBasicOrder", "fulfillOrder"].includes(tx.name), tx.name);
  assert.equal(felts.at(-2) + (felts.at(-1) << 128n), 2n * E18);
  assert.equal(BigInt(calls[0].calldata[1]) + (BigInt(calls[0].calldata[2]) << 128n), 2n * E18);
}
valueToken = 0n;
ok("STRK listing by a seller who enabled receiving: Buy now sends ONE transaction, the value token approve then Seaport with 2 STRK as msg.value");

// ---------------------------------------------------------------- list for sale

await p.evaluate((h) => { location.hash = h; }, `#/item/${REGISTRAR}/${ALICE}`);
await p.waitForSelector("h2.sp-title:text-is('alice.eth')");
const lf = p.locator("section.sp-box:has(h3:text-is('List for sale'))");
// Listing in native STRK needs "Enable receiving from contracts" first.
const curSel = lf.locator("select:has(option[value=native])");
await curSel.selectOption("native");
await lf.locator(".sp-native:has-text('Turn it on once')").waitFor();
assert.ok(await lf.locator("button:text-is('Complete listing')").isDisabled());
assert.match(await lf.locator(".why-off").innerText(), /receiving from contracts/);
const regBefore = chain.sent.length;
await lf.locator(".sp-native button:text-is('Enable receiving from contracts')").click();
await lf.locator(".sp-native .vok").waitFor({ timeout: 20000 });
assert.deepEqual(chain.sent.slice(regBefore).map((t) => t.map((c) => c.entry_point)), [["register_account"]]);
assert.ok(!(await lf.locator("button:text-is('Complete listing')").isDisabled()));
ok("list in STRK: the form explains the receiving requirement, Complete listing is off with the reason; Enable receiving sends HdRegistry.register_account() and turns it on");
await curSel.selectOption({ index: 0 });
await lf.locator("input").first().fill("30");
await p.waitForSelector("dl.sp-sum:has-text('30 tUSD')");
d = await oneTx(p, () => lf.locator("button:text-is('Complete listing')").click());
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[REGISTRAR, "setApprovalForAll"], [SEAPORT, "validate"]]);
assert.deepEqual([...d[0].tx.args], [SEAPORT, true]);
const lo = d[1].tx.args[0][0];
assert.equal(lo.signature, "0x");
const lp = lo.parameters;
assert.equal(lp.offerer, ME);
assert.deepEqual(plain(lp.offer), plain([[BigInt(ITEM.ERC721), REGISTRAR, ALICE, 1n, 1n]]));
assert.deepEqual(plain(lp.consideration), plain([[BigInt(ITEM.ERC20), TUSD, 0n, 30n * E18, 30n * E18, ME]]));
assert.equal(lp.orderType, 0n);
assert.equal(lp.conduitKey, "0x" + "00".repeat(32));
assert.equal(lp.endTime - lp.startTime, 2592000n + 60n);
assert.equal(lp.totalOriginalConsiderationItems, 1n);
await p.waitForSelector(".sp-box button:text-is('Cancel listing')");
assert.match(await p.locator(".sp-box").first().innerText(), /30 tUSD/);
ok("list for sale: ONE transaction setApprovalForAll(Seaport) + Seaport.validate([FULL_OPEN order, 30 tUSD to you, 30 days, conduit key 0, empty signature]); the item shows the listing");

// ---------------------------------------------------------------- accept an offer

const offers = p.locator(".apanel:has(h2:text-is('Offers'))");
assert.match(await offers.innerText(), /10 tUSD/);
d = await oneTx(p, async () => { await offers.locator("button:text-is('Accept')").click(); await p.click("dialog.hdconfirm button.primary"); });
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[SEAPORT, "fulfillOrder"]]);
assert.equal(d[0].tx.args[0].parameters.offerer, BIDDER);
assert.equal(d[0].tx.args[0].parameters.salt, 4n);
assert.match((await listed(p))[0], /you receive 10 tUSD/);
await p.waitForSelector(".sp-item:has-text('Owned by')");
await p.waitForFunction(() => !/Owned by you/.test(document.querySelector(".sp-item").innerText));
ok("accept offer: ONE transaction fulfillOrder(the bidder's order) (approval already set); the item moves to the bidder");

// ---------------------------------------------------------------- make an offer

await p.evaluate((h) => { location.hash = h; }, `#/item/${POSM}/11`);
await p.waitForSelector("h2.sp-title:has-text('#11')");
const of = p.locator("section.sp-box:has(h3:text-is('Make offer'))");
assert.match(await of.innerText(), /Balance: 1,000 tUSD/);
await of.locator("input").first().fill("3");
d = await oneTx(p, () => of.locator("button:text-is('Make offer')").click());
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[TUSD, "approve"], [SEAPORT, "validate"]]);
assert.equal(d[0].tx.args[1], 3n * E18);
const op = d[1].tx.args[0][0].parameters;
assert.deepEqual(plain(op.offer), plain([[BigInt(ITEM.ERC20), TUSD, 0n, 3n * E18, 3n * E18]]));
assert.deepEqual(plain(op.consideration), plain([[BigInt(ITEM.ERC721), POSM, 11n, 1n, 1n, ME]]));
assert.equal(op.endTime - op.startTime, 259200n + 60n);
await p.waitForSelector(".apanel:has(h2:text-is('Offers')) td:has-text('3 tUSD')");
ok("make offer: ONE transaction tUSD.approve(Seaport, 3) + Seaport.validate([3 tUSD for position #11 to you, 3 days]); listed under Offers");

// ---------------------------------------------------------------- account: cancel

await p.evaluate(() => { location.hash = "#/account"; });
await p.waitForSelector(".apanel:has(h2:text-is('Offers made')) td:has-text('3 tUSD')");
await p.waitForSelector(".sp-card:has-text('bob.eth')");
const acct = await p.locator(".sp-view").innerText();
assert.match(acct, /1,000 tUSD/);
assert.match(acct, /bob\.eth/);
assert.match(acct, /Not fillable: the seller no longer holds the item/);
await p.locator("button:has-text('Get test tUSD')").waitFor();
await p.waitForSelector(".sp-card:has-text('bob.eth')");
await shot(p, "account-desktop");
await compactLayouts(p, "account-desktop");
ok("account: balances, faucet, collected items from Transfer logs (bob.eth bought), the alice.eth listing marked inactive after the sale");
d = await oneTx(p, () => p.locator(".apanel:has(h2:text-is('Offers made')) button:text-is('Cancel')").click());
assert.deepEqual(d.map((c) => [c.to, c.tx.name]), [[SEAPORT, "cancel"]]);
const comp = d[0].tx.args[0][0];
assert.equal(comp.offerer, ME);
assert.equal(comp.counter, 0n);
await p.waitForSelector(".apanel:has(h2:text-is('Offers made')) td:has-text('Cancelled')");
ok("cancel offer: ONE transaction Seaport.cancel([OrderComponents with counter 0]); the offer shows cancelled");

// ---------------------------------------------------------------- activity

await p.evaluate(() => { location.hash = "#/activity"; });
await p.waitForSelector(".sp-t td:has-text('offer accepted')");
const acts = await p.locator(".sp-t tbody tr").allInnerTexts();
const kinds = acts.map((r) => r.split("\t")[0].trim());
assert.deepEqual(kinds.slice(0, 6), ["Cancel", "Offer", "Sale offer accepted", "Listing", "Sale", "Sale"].map((k) => k));
await shot(p, "activity-desktop");
await compactLayouts(p, "activity-desktop");
ok(`activity: ${acts.length} events newest first: cancel, offer, accepted offer, listing, two sales, the seeded orders`);
await p.close();

// ---------------------------------------------------------------- mobile

p = await open("/apps/seaport/", { width: 390, height: 844 });
await p.waitForSelector(".sp-card");
const overflow = await p.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
assert.ok(overflow <= 0, `page wider than the screen by ${overflow}px`);
await shot(p, "explore-mobile");
await compactLayouts(p, "explore-mobile");
await p.evaluate((h) => { location.hash = h; }, `#/item/${POSM}/11`);
await p.waitForSelector("h2.sp-title:has-text('#11')");
assert.ok(await p.evaluate(() => document.documentElement.scrollWidth - window.innerWidth) <= 0);
await shot(p, "item-mobile");
await compactLayouts(p, "item-mobile");
ok("mobile (390 px): explore and item pages fit the screen width");
await p.close();

// ---------------------------------------------------------------- an empty order book

chain.events = chain.events.filter((e) => BigInt(e.from_address) !== BigInt(SN[SEAPORT]));
p = await open("/apps/seaport/");
await p.waitForSelector(".estate:has-text('Nothing listed yet')");
assert.equal(await p.locator(".sp-stats .tile").count(), 0);
assert.match(await p.locator(".sp-status").innerText(), /No Seaport orders yet/);
await p.click(".estate button:text-is('Connect wallet to list')");
await p.click("#app-wallet .wbtn.dev");
await p.waitForSelector(".estate a:text-is('List an item')");
await shot(p, "explore-empty");
await compactLayouts(p, "explore-empty");
await p.evaluate(() => { location.hash = "#/activity"; });
await p.waitForSelector(".estate:has-text('No activity yet')");
ok("empty order book: no 0 counters, a designed empty state whose primary action connects, then lists");
await p.close();

await browser.close();
srv.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
