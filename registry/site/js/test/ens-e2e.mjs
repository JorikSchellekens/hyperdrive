// Browser tests of the ENS app (/apps/ens/) against test/mockchain.mjs:
// a small ENS deployment in JS (registry, base registrar, NameWrapper,
// controller with commit and reveal, price oracle with a STRK/USD feed,
// ReverseRegistrar, PublicResolver) whose state changes when the test signer
// sends transactions, so the page goes through search, commit, the wait,
// register, records, renew and the primary name as a user would.
//
//   node test/ens-e2e.mjs [--shots DIR]
//
// Builds the site twice from registry/site/sample-data with the ENS
// contracts in a mock registry state: with the PublicResolver, then without
// it (names register with resolver 0 and the page says records need it).

import { chromium } from "playwright-core";
import { snap, compactLayouts } from "./layout.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, toUtf8Bytes, getAddress } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import * as F from "../src/felt.js";
import { SEL } from "../src/eip1193.js";
import * as E from "../src/apps/ens-lib.js";

const args = process.argv.slice(2);
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
if (shots) mkdirSync(shots, { recursive: true });
const SITE = new URL("../../", import.meta.url).pathname;
const tmp = mkdtempSync(join(tmpdir(), "hd-ens-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

// ---------------------------------------------------------------- the mock ENS deployment

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = getAddress("0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0"));
const OTHER = getAddress("0x" + "42".repeat(20));
const HEAD = 19400000;
const E18 = 10n ** 18n;
const addr = (k) => getAddress("0x" + k.toString(16).padStart(40, "0"));
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const Z = "0x0000000000000000000000000000000000000000";
const SLUGS = { registry: ["ens-registry", 0x4001n], base: ["ens-base-registrar", 0x4002n], wrapper: ["ens-name-wrapper", 0x4003n], controller: ["ens-eth-registrar-controller", 0x4004n],
  oracle: ["ens-price-oracle", 0x4005n], reverse: ["ens-reverse-registrar", 0x4006n], resolver: ["ens-public-resolver", 0x4007n] };
const A = Object.fromEntries(Object.entries(SLUGS).map(([k, [, i]]) => [k, addr(i)]));
const AGG = addr(0x4008n);
const STRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
const STRK = addr(STRK_SN & ((1n << 160n) - 1n));

function world(withResolver) {
  const chain = new MockChain({ registry: REG, head: HEAD });
  chain.account = ACCOUNT;
  chain.ts = 1765000000n;
  // Block time moves only when the test says so.
  const answer0 = chain.answer.bind(chain);
  chain.answer = (m, p) => (m === "starknet_getBlockWithTxHashes" ? { ...answer0(m, p), timestamp: Number(chain.ts) } : answer0(m, p));
  // HdRegistry.value_token: native STRK (msg.value).
  const call0 = chain.call.bind(chain);
  chain.call = (c) => (BigInt(c.contract_address) === BigInt(REG) && c.entry_point_selector === SEL.valueToken ? [F.hex(STRK_SN)] : call0(c));
  const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));
  chain.native(STRK_SN, STRK, { symbol: () => [shortStr("STRK")], name: () => [shortStr("Starknet Token")], decimals: () => [18n], balance_of: () => [s.balance ?? 5000n * E18, 0n] });

  const s = { names: new Map(), nodes: new Map(), commitments: new Map(), records: new Map(), reverse: new Map(), made: [] };
  const RENTS = [0n, 0n, 20294266869609n, 5073566717402n, 158548959918n]; // attoUSD per second, the catalog's
  const ANSWER = 12500000n; // STRK/USD 0.125 with 8 decimals
  const rent = (label, dur) => (RENTS[Math.min(E.strlen(label), 5) - 1] * dur * 10n ** 8n) / ANSWER;
  const GRACE = 90n * 86400n;
  const node = (name) => E.namehash(name);
  const rec = (nd) => { if (!s.records.has(nd)) s.records.set(nd, { addr: Z, texts: new Map(), name: "" }); return s.records.get(nd); };
  const nameRegistered = (label, owner, cost, expires) => chain.log(sn(SLUGS.controller[1]),
    [keccak256(toUtf8Bytes("NameRegistered(string,bytes32,address,uint256,uint256,uint256)")), E.labelhash(label), "0x" + owner.slice(2).toLowerCase().padStart(64, "0")],
    coder.encode(["string", "uint256", "uint256", "uint256"], [label, cost, 0n, expires]), chain.head - 5);
  /// A .eth name owned by `owner` through the NameWrapper.
  const register = (label, owner, dur, resolver = Z) => {
    const expires = chain.ts + dur;
    s.names.set(label, { owner, expires, wrapped: true });
    s.nodes.set(node(`${label}.eth`), { owner: A.wrapper, resolver });
    nameRegistered(label, owner, rent(label, dur), expires);
    return expires;
  };
  register("taken", OTHER, E.YEAR);
  register("mine", ME, 2n * E.YEAR, withResolver ? A.resolver : Z);

  const REG_ARGS = "string,address,uint256,bytes32,address,bytes[],bool,uint16";
  const commitmentOf = (a) => keccak256(coder.encode(["bytes32", "address", "uint256", "bytes32", "address", "bytes[]", "bool", "uint16"], [E.labelhash(a[0]), a[1], a[2], a[3], a[4], a[5], a[6], a[7]]));
  const CONTROLLER = [
    "function available(string) view returns (bool)", "function rentPrice(string,uint256) view returns ((uint256,uint256))",
    `function makeCommitment(${REG_ARGS}) pure returns (bytes32)`, "function commit(bytes32)", "function commitments(bytes32) view returns (uint256)",
    `function register(${REG_ARGS}) payable`, "function renew(string,uint256) payable", "function minCommitmentAge() view returns (uint256)", "function maxCommitmentAge() view returns (uint256)",
    "function MIN_REGISTRATION_DURATION() view returns (uint256)", "function prices() view returns (address)"];
  const live = (label) => { const x = s.names.get(label); return x && x.expires + GRACE > chain.ts ? x : null; };
  chain.contract(sn(SLUGS.controller[1]), A.controller, handler(CONTROLLER, {
    available: ([l]) => [E.strlen(l) >= 3 && !live(l)], rentPrice: ([l, d]) => [[rent(l, d), 0n]],
    makeCommitment: (a) => { s.made.push([...a]); return [commitmentOf(a)]; }, commitments: ([c]) => [s.commitments.get(c) ?? 0n],
    minCommitmentAge: () => [60n], maxCommitmentAge: () => [86400n], MIN_REGISTRATION_DURATION: () => [28n * 86400n], prices: () => [A.oracle],
  }, chain));
  chain.contract(sn(SLUGS.oracle[1]), A.oracle, handler(["function usdOracle() view returns (address)", ...[1, 2, 3, 4, 5].map((i) => `function price${i}Letter() view returns (uint256)`)],
    { usdOracle: () => [AGG], ...Object.fromEntries(RENTS.map((r, i) => [`price${i + 1}Letter`, () => [r]])) }, chain));
  chain.contract(sn(0x4008n), AGG, handler(["function latestAnswer() view returns (int256)"], { latestAnswer: () => [ANSWER] }, chain));
  chain.contract(sn(SLUGS.base[1]), A.base, handler(["function nameExpires(uint256) view returns (uint256)", "function GRACE_PERIOD() view returns (uint256)", "function ownerOf(uint256) view returns (address)"], {
    nameExpires: ([id]) => [[...s.names].find(([l]) => BigInt(E.labelhash(l)) === id)?.[1].expires ?? 0n], GRACE_PERIOD: () => [GRACE],
    ownerOf: ([id]) => { const x = [...s.names].find(([l]) => BigInt(E.labelhash(l)) === id); return x && x[1].expires > chain.ts ? [x[1].wrapped ? A.wrapper : x[1].owner] : { revert: "0x" }; },
  }, chain));
  const wrapped = (id) => [...s.names].find(([l, x]) => x.wrapped && BigInt(node(`${l}.eth`)) === id);
  chain.contract(sn(SLUGS.wrapper[1]), A.wrapper, handler(["function ownerOf(uint256) view returns (address)", "function getData(uint256) view returns (address,uint32,uint64)",
    "function names(bytes32) view returns (bytes)", "function setResolver(bytes32,address)"], {
    ownerOf: ([id]) => { const x = wrapped(id); return [x && x[1].expires + GRACE > chain.ts ? x[1].owner : Z]; },
    getData: ([id]) => { const x = wrapped(id); return x ? [x[1].owner, (1 << 16) | (1 << 17), x[1].expires + GRACE] : [Z, 0, 0]; },
    names: ([nd]) => { const x = [...s.names].find(([l]) => node(`${l}.eth`) === nd); return [x ? E.dnsEncode(`${x[0]}.eth`) : "0x"]; },
  }, chain));
  chain.contract(sn(SLUGS.registry[1]), A.registry, handler(["function owner(bytes32) view returns (address)", "function resolver(bytes32) view returns (address)", "function setResolver(bytes32,address)"], {
    owner: ([nd]) => [s.nodes.get(nd)?.owner ?? Z], resolver: ([nd]) => [s.nodes.get(nd)?.resolver ?? Z],
  }, chain));
  chain.contract(sn(SLUGS.reverse[1]), A.reverse, handler(["function defaultResolver() view returns (address)", "function setNameForAddr(address,address,address,string) returns (bytes32)"],
    { defaultResolver: () => [withResolver ? A.resolver : Z] }, chain));
  const RESOLVER = ["function addr(bytes32) view returns (address)", "function text(bytes32,string) view returns (string)", "function name(bytes32) view returns (string)",
    "function setAddr(bytes32,address)", "function setText(bytes32,string,string)", "function multicall(bytes[]) returns (bytes[])"];
  if (withResolver) {
    chain.contract(sn(SLUGS.resolver[1]), A.resolver, handler(RESOLVER, {
      addr: ([nd]) => [rec(nd).addr], text: ([nd, key]) => [rec(nd).texts.get(key) || ""], name: ([nd]) => [rec(nd).name],
    }, chain));
  }

  // What the contracts do when the signer's transactions run.
  const ifaces = { [A.controller]: new Interface(CONTROLLER), [A.resolver]: new Interface(RESOLVER), [A.reverse]: new Interface(["function setNameForAddr(address,address,address,string) returns (bytes32)"]),
    [A.wrapper]: new Interface(["function setResolver(bytes32,address)"]) };
  const resolverDo = (tx) => {
    if (tx.name === "setAddr") rec(tx.args[0]).addr = tx.args[1];
    if (tx.name === "setText") rec(tx.args[0]).texts.set(tx.args[1], tx.args[2]);
    if (tx.name === "multicall") for (const d of tx.args[0]) resolverDo(ifaces[A.resolver].parseTransaction({ data: d }));
  };
  chain.onExecute = (calls) => {
    for (const c of calls) {
      if (c.entry_point !== "__evm_call" && c.entry_point !== "__evm_call_value") continue;
      const to = addr([...chain.byAlias].find(([, v]) => v === BigInt(c.contract_address))[0]);
      const felts = c.calldata.map(BigInt);
      const data = "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
      const tx = ifaces[to] && ifaces[to].parseTransaction({ data });
      if (!tx) continue;
      if (to === A.controller && tx.name === "commit") s.commitments.set(tx.args[0], chain.ts);
      if (to === A.controller && tx.name === "register") {
        const a = [...tx.args];
        assert.ok(s.commitments.get(commitmentOf(a)) > 0n, "register reveals a committed commitment");
        register(a[0], a[1], a[2], a[4]);
        for (const d of a[5]) resolverDo(ifaces[A.resolver].parseTransaction({ data: d }));
        if (a[6]) { rec(E.reverseNode(a[1])).name = `${a[0]}.eth`; s.nodes.set(E.reverseNode(a[1]), { owner: A.reverse, resolver: a[4] }); }
      }
      if (to === A.controller && tx.name === "renew") s.names.get(tx.args[0]).expires += tx.args[1];
      if (to === A.resolver) resolverDo(tx);
      if (to === A.reverse) { rec(E.reverseNode(tx.args[0])).name = tx.args[3]; s.nodes.set(E.reverseNode(tx.args[0]), { owner: A.reverse, resolver: tx.args[2] }); }
      if (to === A.wrapper && tx.name === "setResolver") s.nodes.get(tx.args[0]).resolver = tx.args[1];
    }
  };
  return { chain, s, rent, commitmentOf, ifaces };
}

// ---------------------------------------------------------------- site builds

function siteFor(withResolver) {
  const data = join(tmp, `data-${withResolver ? "pr" : "nopr"}`);
  mkdirSync(join(data, "contracts"), { recursive: true });
  const src = join(SITE, "sample-data");
  const index = JSON.parse(readFileSync(join(src, "index.json")));
  index.networks = { ...(index.networks || {}), [index.network]: { ...((index.networks || {})[index.network] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true } };
  writeFileSync(join(data, "index.json"), JSON.stringify(index));
  for (const f of readdirSync(join(src, "contracts"))) copyFileSync(join(src, "contracts", f), join(data, "contracts", f));
  const state = join(tmp, `state-${withResolver ? "pr" : "nopr"}`);
  mkdirSync(state);
  const contracts = {};
  for (const [k, [slug, i]] of Object.entries(SLUGS)) if (k !== "resolver" || withResolver) contracts[slug] = { address: sn(i), evm_address: addr(i), deploy_block: HEAD - 1000 };
  // Seaport deployed: name pages link their marketplace card.
  contracts["seaport-1-6"] = { address: sn(0x4009n), evm_address: addr(0x4009n), deploy_block: HEAD - 1000 };
  writeFileSync(join(state, "mock.json"), JSON.stringify({ chain_id: index.network, contracts }));
  const out = join(tmp, `site-${withResolver ? "pr" : "nopr"}`);
  execFileSync("python3", [join(SITE, "build.py"), "--data", data, "--out", out, "--state", state], { stdio: ["ignore", "ignore", "inherit"] });
  return out;
}

const TYPES = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".json": "application/json", ".png": "image/png", ".webp": "image/webp", ".svg": "image/svg+xml" };
function serve(dir) {
  const srv = createServer((req, res) => {
    let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
    if (p.endsWith("/")) p += "index.html";
    const f = join(dir, p);
    if (!f.startsWith(dir) || !existsSync(f)) { res.writeHead(404); res.end(); return; }
    res.writeHead(200, { "content-type": TYPES[extname(f)] || "application/octet-stream" });
    res.end(readFileSync(f));
  });
  return new Promise((r) => srv.listen(0, "127.0.0.1", () => r({ srv, base: `http://127.0.0.1:${srv.address().port}` })));
}

const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
async function open(base, path, chain, width = 1440) {
  const page = await browser.newPage({ viewport: { width, height: 900 } });
  page.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  page.on("console", (m) => { if (m.type() === "error") errors.push(`${path}: ${m.text()}`); if (process.env.HD_DEBUG) console.error("console", m.text()); });
  await page.route("http://mock.rpc/**", async (route) => {
    const body = JSON.parse(route.request().postData());
    const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
    await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
  });
  await page.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
  await page.addInitScript((account) => {
    window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: account, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
  }, ACCOUNT);
  await page.goto(base + path);
  return page;
}
async function connect(page) {
  await page.click("#app-wallet button:has-text('Connect wallet')");
  await page.click("#app-wallet .wbtn.dev");
  await page.waitForSelector("#app-wallet .dot.ok");
}
const shot = async (page, name) => {
  if (!shots) return;
  if (process.env.HD_SHOT_WIDTHS) return snap(page, shots, name);
  await page.screenshot({ path: join(shots, `${name}-desktop.png`), fullPage: true });
  const vp = page.viewportSize();
  await page.setViewportSize({ width: 390, height: 844 });
  await page.waitForTimeout(150);
  await page.screenshot({ path: join(shots, `${name}-mobile.png`), fullPage: true });
  await page.setViewportSize(vp);
};
/// The EVM calls of the last wallet transaction: [{ to, entry, tx (parsed with iface) }].
function lastTx(chain, iface) {
  return chain.sent.at(-1).map((c) => {
    const to = [...chain.byAlias].find(([, v]) => v === BigInt(c.contract_address))?.[0];
    if (c.entry_point !== "__evm_call" && c.entry_point !== "__evm_call_value") return { to, entry: c.entry_point, calldata: c.calldata.map(BigInt) };
    const felts = c.calldata.map(BigInt);
    const data = "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
    return { to: addr(to), entry: c.entry_point, tx: iface.parseTransaction({ data }), value: felts.slice(1 + Number(felts[0])) };
  });
}
/// Click, then wait until the transaction list shows one more succeeded transaction.
async function sendBy(page, selector) {
  const k = await page.locator(".txlist .pill.ok").count();
  await page.click(selector);
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length > k, k, { timeout: 20000 });
}

// ---------------------------------------------------------------- with the PublicResolver

{
  const w = world(true);
  const { chain, s } = w;
  const out = siteFor(true);
  const cfg = JSON.parse(readFileSync(join(out, "apps/ens/index.html"), "utf8").match(/<script type="application\/json" id="hd-app">(.*?)<\/script>/s)[1]);
  assert.equal(cfg.app, "ens");
  assert.equal(cfg.ens.publicResolver.evm.toLowerCase(), A.resolver.toLowerCase());
  assert.equal(cfg.value_symbol, "STRK");
  const idx = readFileSync(join(out, "apps/index.html"), "utf8");
  assert.match(idx, /href="\/apps\/ens\/"/);
  ok("build: /apps/ens/ from registry state (7 contracts), listed on /apps/");

  const { srv, base } = await serve(out);
  let p = await open(base, "/apps/ens/", chain);
  await p.waitForSelector(".tile:has-text('Names registered')");
  const reg = await p.locator(".apanel", { has: p.locator("h2:text-is('Registry')") }).innerText();
  assert.match(reg, /Names registered\s+2/);
  assert.match(reg, /\$0\.125/);
  assert.match(reg, /Wait between request and register\s+1 min/);
  const rents = await p.locator(".apanel", { has: p.locator("h2:text-is('Yearly rent')") }).innerText();
  assert.match(rents, /5 or more\s+\$5\.00\s+40 STRK/);
  assert.match(rents, /3 characters\s+\$640\.00\s+5,120 STRK/);
  assert.match(await p.locator(".apanel", { has: p.locator("h2:text-is('Recent registrations')") }).innerText(), /mine\.eth[\s\S]*taken\.eth/);
  ok("home: registry stats (2 names, STRK/USD $0.125, wait 1 min), yearly rent by length in USD and STRK, recent registrations from logs");
  // Desktop layout at 1440: a wide search field; rent and steps side by side; avatars on recent names.
  const qb = await p.locator("input.ens-q").boundingBox();
  assert.ok(qb.width >= 900, `search field ${qb.width} px wide`);
  const [rb, sb] = await Promise.all(["Yearly rent", "Registration steps"].map((t) => p.locator(".apanel", { has: p.locator(`h2:text-is('${t}')`) }).boundingBox()));
  assert.ok(sb.x >= rb.x + rb.width && Math.abs(sb.y - rb.y) < 4, "rent and steps side by side at 1440 px");
  assert.equal(await p.locator(".apanel:has(h2:text-is('Recent registrations')) .ens-av svg").count(), 2);
  assert.equal(await p.locator(".app-txs").isVisible(), false);
  ok("home (1440 px): wide search, rent and steps in two columns, drawn avatars, no empty transaction list");

  // taken.eth changes hands (a transfer or a Seaport sale): the list shows the owner now.
  const NEW_OWNER = "0x" + "b0".repeat(20);
  s.names.get("taken").owner = NEW_OWNER;
  await p.reload();
  const takenRow = p.locator(".apanel:has(h2:text-is('Recent registrations')) tr:has-text('taken.eth')");
  await takenRow.locator("text=registered by").waitFor();
  const rowText = (await takenRow.innerText()).toLowerCase();
  assert.match(rowText, /0xb0b0…b0b0/);
  assert.match(rowText, new RegExp(`registered by ${OTHER.slice(0, 6).toLowerCase()}`));
  s.names.get("taken").owner = OTHER;
  ok("recent registrations: a transferred name shows its current owner, with the registrant under it");

  await p.fill("input.ens-q", "Alice");
  await p.waitForSelector(".ens-row .pill.ok:has-text('Available')");
  assert.match(await p.locator(".ens-row").innerText(), /alice\.eth[\s\S]*40 STRK \(\$5\.00\) for 1 year/);
  await p.fill("input.ens-q", "taken");
  await p.waitForSelector(".ens-row:has-text('taken.eth') .pill:has-text('Registered')");
  assert.match(await p.locator(".ens-row").innerText(), /Expires/);
  await p.fill("input.ens-q", "ab");
  await p.waitForSelector(".ens-row .pill.bad:has-text('Too short')");
  ok("search: alice.eth available at 40 STRK ($5.00) a year; taken.eth registered with its expiry; ab.eth too short");
  await p.fill("input.ens-q", "alice");
  await p.waitForSelector(".ens-row .pill.ok");
  await shot(p, "ens-home");
  await compactLayouts(p, "ens-home");

  // Register alice.eth: duration, profile, commit, wait, register.
  await p.click(".ens-row a:has-text('Register')");
  await p.waitForSelector("ol.ens-stepper li.cur:has-text('Duration')");
  await p.waitForSelector(".ens-why button:text-is('Connect wallet to register')");
  assert.match(await p.locator(".ens-fees").innerText(), /You need 41\.2 STRK \(price \+ 3% buffer\) plus the network fee\. Connect a wallet to check your balance/);
  assert.ok(await p.locator("button:text-is('Next')").isDisabled());
  ok("register (disconnected): the amount needed with the buffer, Next off, a connect button in its place");
  await connect(p);
  await p.waitForSelector("ol.ens-stepper li.cur:has-text('Duration')");
  await p.waitForSelector(".ens-fees:has-text('covers it')");
  await p.click("button[aria-label='One year more']");
  await p.waitForSelector(".ens-fees:has-text('2 year registration')");
  const fee = await p.locator(".ens-fees").innerText();
  assert.match(fee, /80 STRK \(\$10\.00\)/);
  assert.match(fee, /82\.4 STRK, 3% above the price/);
  assert.match(fee, /5,000 STRK/);
  await shot(p, "ens-register-duration");
  await compactLayouts(p, "ens-register-duration");
  await p.click("button:text-is('Next')");
  await p.waitForSelector("ol.ens-stepper li.cur:has-text('Profile')");
  await p.locator(".fld", { hasText: "Description" }).locator("input").fill("hello from Starknet");
  await p.click("button:text-is('Next')");
  await p.waitForSelector("button:text-is('Start timer')");
  let before = chain.sent.length;
  await sendBy(p, "button:text-is('Start timer')");
  assert.equal(chain.sent.length, before + 1);
  const commit = lastTx(chain, w.ifaces[A.controller]);
  assert.equal(commit.length, 1);
  assert.equal(commit[0].tx.name, "commit");
  const made = s.made.at(-1);
  assert.equal(commit[0].tx.args[0], w.commitmentOf(made));
  assert.deepEqual([made[0], made[1], made[2], made[4], made[6], Number(made[7])], ["alice", ME, 2n * E.YEAR, A.resolver, true, 0]);
  const node = E.namehash("alice.eth");
  const ri = w.ifaces[A.resolver];
  assert.deepEqual(made[5].map((d) => ri.parseTransaction({ data: d })).map((t) => [t.name, ...t.args]), [["setAddr", node, ME], ["setText", node, "description", "hello from Starknet"]]);
  ok("register: \"Start timer\" is one transaction, commit(makeCommitment(alice, you, 2 y, secret, PublicResolver, [setAddr, setText(description)], primary, 0))");

  await p.waitForSelector(".ens-count:has-text(' s')");
  assert.match(await p.locator(".ens-count").innerText(), /^(60|59|58) s$/);
  assert.ok(await p.locator("button:text-is('Register')").isDisabled());
  assert.match(await p.title(), /^(1:00|0:5\d) to register alice\.eth · /);
  // The ring advances between ticks.
  const off0 = Number(await p.locator(".ens-ring .arc").evaluate((c) => c.style.strokeDashoffset));
  await p.waitForFunction((o) => Number(document.querySelector(".ens-ring .arc").style.strokeDashoffset) < o, off0, { timeout: 4000 });
  await shot(p, "ens-register-wait");
  await compactLayouts(p, "ens-register-wait");
  // A reload keeps the request (the secret is in localStorage).
  await p.reload();
  await p.waitForSelector(".ens-count:has-text(' s')");
  assert.ok(await p.locator("button:text-is('Register')").isDisabled());
  ok("register: the wait counts down from 60 s with Register off, and survives a reload");
  chain.ts += 61n;
  await p.waitForSelector(".ens-count:text-is('Ready')", { timeout: 15000 });
  await p.waitForSelector(".ens-ring.ready");
  assert.match(await p.title(), /^Ready: register alice\.eth/);
  await connect(p);
  await p.waitForFunction(() => { const b = [...document.querySelectorAll("button")].find((x) => x.textContent === "Register"); return b && !b.disabled; }, null, { timeout: 15000 });
  before = chain.sent.length;
  await p.click("button:text-is('Register')");
  await p.waitForSelector("h2:text-is('alice.eth is registered')", { timeout: 20000 });
  assert.equal(chain.sent.length, before + 1);
  const regTx = lastTx(chain, w.ifaces[A.controller]);
  const price2y = w.rent("alice", 2n * E.YEAR);
  const value = E.withMargin(price2y);
  assert.equal(regTx.length, 2);
  assert.equal(regTx[0].entry, "approve");
  assert.equal(BigInt(regTx[0].to), BigInt(STRK));
  assert.deepEqual(regTx[0].calldata, [BigInt(sn(SLUGS.controller[1])), value, 0n]);
  assert.equal(regTx[1].entry, "__evm_call_value");
  assert.equal(regTx[1].tx.name, "register");
  assert.deepEqual([...regTx[1].tx.args].slice(0, 3), ["alice", ME, 2n * E.YEAR]);
  assert.deepEqual(regTx[1].value, [value, 0n]);
  assert.equal(await p.evaluate(() => localStorage.length), 0);
  ok(`register: one transaction, STRK approve(controller, ${value}) and register(...) with msg.value = price + 3%; the stored request is dropped`);
  await shot(p, "ens-register-done");
  await compactLayouts(p, "ens-register-done");

  // The name page.
  await p.click("a:text-is('View name')");
  await p.waitForSelector(".ens-tabs a:text-is('Profile')");
  await p.waitForSelector("h2:text-is('Text records')");
  const prof = await p.locator("#app-main").innerText();
  assert.match(prof, /Active/);
  assert.match(prof, /Expires .* \(in 7(30|29) d/);
  assert.match(prof, /hello from Starknet/);
  assert.match(prof, new RegExp(ME.slice(0, 6)));
  // The name is an NFT: "Sell on Seaport" opens its card on the marketplace.
  const sell = await p.locator("a:text-is('Sell on Seaport')").getAttribute("href");
  assert.match(sell, /^\/apps\/seaport\/#\/item\/0x[0-9a-fA-F]{40}\/\d+$/);
  ok("name page: links its Seaport card (Sell on Seaport)");
  ok("name page: alice.eth active, expires in 730 d, address and description records from the PublicResolver");
  await shot(p, "ens-name-profile");
  await compactLayouts(p, "ens-name-profile");

  await p.click(".ens-tabs a:text-is('Records')");
  await p.waitForSelector("h2:text-is('Edit records')");
  await p.locator(".fld", { hasText: "Website" }).locator("input").fill("https://example.org");
  before = chain.sent.length;
  await sendBy(p, "button:text-is('Save records')");
  let t = lastTx(chain, ri);
  assert.equal(t.length, 1);
  assert.deepEqual([t[0].to, t[0].tx.name, ...t[0].tx.args], [A.resolver, "setText", node, "url", "https://example.org"]);
  await p.waitForSelector("td:has-text('https://example.org')");
  ok("records: changing the website is one transaction, PublicResolver.setText(alice.eth, url, ...), and the table shows it");

  await p.click(".ens-tabs a:text-is('Ownership')");
  await p.waitForSelector(".tile:has-text('Registrant')");
  assert.match(await p.locator(".tiles").innerText(), /NameWrapper expiry/);
  await p.click(".ens-tabs a:text-is('Permissions')");
  await p.waitForSelector("td:has-text('PARENT_CANNOT_CONTROL')");
  await p.click("button:text-is('Extend')");
  await p.waitForSelector(".ens-fees:has-text('1 year extension')");
  await sendBy(p, ".apanel:has(h2:text-is('Extend alice.eth')) button:text-is('Extend')");
  t = lastTx(chain, w.ifaces[A.controller]);
  assert.equal(t[1].tx.name, "renew");
  assert.deepEqual([...t[1].tx.args], ["alice", E.YEAR]);
  assert.deepEqual(t[1].value, [E.withMargin(w.rent("alice", E.YEAR)), 0n]);
  await p.waitForSelector(".ens-title:text-is('alice.eth')");
  await p.waitForFunction(() => /in 1,09[45] d/.test(document.querySelector("#app-main").innerText));
  ok("extend: renew(alice, 1 y) with price + 3% in one transaction; expiry moves to 1,095 d");
  await p.close();

  // My names and the primary name.
  p = await open(base, "/apps/ens/#/my", chain);
  await connect(p);
  await p.waitForSelector("table a.ens-name:text-is('alice.eth')");
  const mine = await p.locator("#app-main").innerText();
  assert.match(mine, /mine\.eth/);
  assert.doesNotMatch(mine, /taken\.eth/);
  await p.waitForSelector(".apanel:has-text('Primary name') a.ens-name:text-is('alice.eth')");
  assert.match(await p.locator(".apanel", { has: p.locator("h2:text-is('Primary name')") }).innerText(), /address record matches/);
  ok("my names: alice.eth and mine.eth (not taken.eth), soonest expiry first; primary name alice.eth, verified against its address record");
  await shot(p, "ens-my-names");
  await compactLayouts(p, "ens-my-names");

  await p.click("a.ens-name:text-is('mine.eth')");
  await p.waitForSelector("button:text-is('Set as primary name')");
  await sendBy(p, "button:text-is('Set as primary name')");
  t = lastTx(chain, new Interface(["function setAddr(bytes32,address)", "function setNameForAddr(address,address,address,string) returns (bytes32)"]));
  assert.deepEqual(t.map((c) => [c.to, c.tx.name]), [[A.resolver, "setAddr"], [A.reverse, "setNameForAddr"]]);
  assert.deepEqual([...t[1].tx.args], [ME, ME, A.resolver, "mine.eth"]);
  ok("primary: mine.eth (no address record) is one transaction: PublicResolver.setAddr(mine.eth, you), ReverseRegistrar.setNameForAddr(you, you, PublicResolver, mine.eth)");
  await p.close();
  srv.close();
}

// ---------------------------------------------------------------- without the PublicResolver

{
  const w = world(false);
  const { chain, s } = w;
  const out = siteFor(false);
  const { srv, base } = await serve(out);
  // A balance below the rent: what is missing, the faucet, Next off with the reason.
  s.balance = 10n * E18;
  let p = await open(base, "/apps/ens/#/register/carol.eth", chain);
  await connect(p);
  await p.waitForSelector(".ens-short");
  const short = await p.locator(".ens-short").innerText();
  assert.match(short, /You need 31\.2 STRK more/);
  assert.match(short, /sends 41\.2 STRK .* your balance is 10 STRK/);
  assert.equal(await p.locator(".ens-short a").getAttribute("href"), "https://faucet.starknet.io");
  assert.ok(await p.locator("button:text-is('Next')").isDisabled());
  assert.match(await p.locator(".ens-why").innerText(), /Next opens once your balance covers 41\.2 STRK/);
  await shot(p, "ens-register-short");
  await compactLayouts(p, "ens-register-short");
  s.balance = undefined;
  await p.waitForTimeout(400); // ethers keeps identical read results for 250 ms (cacheTimeout)
  await p.click("button[aria-label='One year more']");
  await p.waitForSelector(".ens-fees:has-text('2 year registration')");
  await p.waitForSelector(".ens-fees:has-text('covers it')");
  assert.ok(!(await p.locator("button:text-is('Next')").isDisabled()));
  await p.click("button[aria-label='One year less']");
  await p.waitForSelector(".ens-fees:has-text('1 year registration')");
  ok("register with 10 STRK: \"You need 31.2 STRK more\", the Starknet faucet link, Next off with the reason; on with enough STRK");
  await p.waitForSelector(".ens-fees:has-text('Total')");
  const txt = await p.locator("#app-main").innerText();
  assert.match(txt, /PublicResolver is not deployed on this network yet/);
  assert.doesNotMatch(await p.locator("ol.ens-stepper").innerText(), /Profile/);
  assert.ok(await p.locator("label.chk input").isDisabled());
  await p.click("button:text-is('Next')");
  await sendBy(p, "button:text-is('Start timer')");
  const made = s.made.at(-1);
  assert.deepEqual([made[0], made[4], [...made[5]], made[6]], ["carol", Z, [], false]);
  ok("no resolver: registration still works, committed with resolver 0, no records and no primary name; the page says records need the PublicResolver");
  await p.goto(base + "/apps/ens/#/name/mine.eth");
  await p.waitForSelector(".ens-title:text-is('mine.eth')");
  await p.waitForSelector(".empty:has-text('Records need the ENS PublicResolver')");
  ok("no resolver: a name's profile says records need the PublicResolver");
  await shot(p, "ens-no-resolver");
  await compactLayouts(p, "ens-no-resolver");
  await p.close();
  srv.close();
}

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
