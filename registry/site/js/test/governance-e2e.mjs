// Browser tests of /governance/ (the landing page and the governance app;
// /apps/governance/ redirects there), the home page's governance band and the
// "Governed by STRK holders" badge, against test/mockchain.mjs (playwright-core
// with the installed Chrome; nothing talks to a network):
//
//   node test/governance-e2e.mjs [site data dir] [--shots DIR]
//
// The mock chain has the Governor, timelock, VSTRKVotes and TokenStreams
// (EVM contracts as JS handlers), native STRK and vSTRK (Starknet entry
// points), Morpho Blue and the PoolManager owned by the timelock, five
// proposals (Active, Succeeded, Queued and ready, Defeated, Pending) and two
// streams. A test signer records what the page sends; each check decodes the
// one wallet transaction an action sends.

import { chromium } from "playwright-core";
import { snap, compactLayouts, headerLayout } from "./layout.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, copyFileSync, rmSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { Interface, AbiCoder, keccak256, id as textHash, toUtf8Bytes } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import * as F from "../src/felt.js";
import { GOVERNOR_ABI, STREAMS_ABI, MORPHO_OWNER_ABI, POOL_MANAGER_OWNER_ABI, TOKEN_ABI } from "../src/apps/governance-abi.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
const dataArg = args.find((a) => !a.startsWith("--") && a !== shots);
const data = dataArg || (existsSync(join(SITE, "data", "index.json")) ? join(SITE, "data") : join(SITE, "sample-data"));
const tmp = mkdtempSync(join(tmpdir(), "hd-gov-"));
const coder = AbiCoder.defaultAbiCoder();
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);
if (shots) mkdirSync(shots, { recursive: true });

// ---------------------------------------------------------------- the mock chain

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = "0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0");
const HEAD = 19400000;
const NOW = 1765000000n;
const E18 = 10n ** 18n;
const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;
const addr = (k) => "0x" + BigInt(k).toString(16).padStart(40, "0");
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const [GOV, TL, VOTES, STREAMS, MORPHO, PM, TUSD, VAULT, OTHER] = [0x4001n, 0x4002n, 0x4003n, 0x4004n, 0x4005n, 0x4006n, 0x4007n, 0x4008n, 0x4999n].map(addr);
const [GOV_SN, TL_SN, VOTES_SN, STREAMS_SN, MORPHO_SN, PM_SN, TUSD_SN, VAULT_SN] = [0x4001n, 0x4002n, 0x4003n, 0x4004n, 0x4005n, 0x4006n, 0x4007n, 0x4008n].map(sn);
const STRK_SN = 0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938dn;
const STRK = addr(STRK_SN & ((1n << 160n) - 1n));
const VSTRK_SN = 0x035c332b8de00874e702b4831c84b22281fb3246f714475496d74e644f35d492n;
const VSTRK = addr(VSTRK_SN & ((1n << 160n) - 1n));
const shortStr = (s) => BigInt("0x" + Buffer.from(s).toString("hex"));

// Native STRK and vSTRK: the account holds 1,000 STRK and 250 vSTRK delegated to itself.
chain.native(STRK_SN, STRK, {
  symbol: () => [shortStr("STRK")], name: () => [shortStr("Starknet Token")], decimals: () => [18n],
  balance_of: ([who]) => [who === BigInt(TL_SN) ? 5000n * E18 : 1000n * E18, 0n], allowance: () => [0n, 0n], total_supply: () => [10n ** 9n * E18, 0n],
});
chain.native(VSTRK_SN, VSTRK, {
  total_supply: () => [1844n * E18, 0n], get_votes: () => [250n * E18, 0n], get_past_votes: () => [250n * E18, 0n], balance_of: () => [250n * E18, 0n], delegates: () => [BigInt(ACCOUNT)],
});

const gIface = new Interface(GOVERNOR_ABI);
const sIface = new Interface(STREAMS_ABI);
const mIface = new Interface(MORPHO_OWNER_ABI);
const pIface = new Interface(POOL_MANAGER_OWNER_ABI);
const tIface = new Interface(TOKEN_ABI);
const MP = [TUSD, STRK, addr(0x4100n), addr(0x4101n), 77n * 10n ** 16n];

// Proposals: [description, targets, calldatas, state, voteStart, voteEnd, votes (against, for, abstain), eta].
const P = [
  ["# Enable LLTV 91.5% on Morpho Blue\n\nLets markets use a 91.5% liquidation LTV.", [MORPHO], [mIface.encodeFunctionData("enableLltv", [915n * 10n ** 15n])], 1, NOW - 100n, NOW + 200n, [10n * E18, 120n * E18, 5n * E18], 0n],
  ["# Stream 1,000 STRK to the grants account\n\nThirty days.", [STRK, STREAMS],
    [tIface.encodeFunctionData("approve", [STREAMS, 1000n * E18]), sIface.encodeFunctionData("create", [OTHER, STRK, 385802469135802n, 2592000n])], 4, NOW - 1000n, NOW - 700n, [0n, 300n * E18, 0n], 0n],
  ["# Set the Uniswap v4 protocol fee controller", [PM], [pIface.encodeFunctionData("setProtocolFeeController", [OTHER])], 5, NOW - 2000n, NOW - 1700n, [0n, 200n * E18, 0n], NOW - 10n],
  ["# Set a 10% fee on the STRK / tUSD market", [MORPHO], [mIface.encodeFunctionData("setFee", [MP, 10n ** 17n])], 3, NOW - 3000n, NOW - 2700n, [50n * E18, E18, 0n], 0n],
  ["# Cancel stream #0", [STREAMS], [sIface.encodeFunctionData("cancel", [0n])], 0, NOW + 30n, NOW + 330n, [0n, 0n, 0n], 0n],
];
const idOf = (targets, values, calldatas, desc) => BigInt(keccak256(coder.encode(["address[]", "uint256[]", "bytes[]", "bytes32"], [targets, values, calldatas, textHash(desc)])));
const props = new Map();
const created = (desc, targets, calldatas, state, start, end, votes, eta, block) => {
  const values = targets.map(() => 0n);
  const id = idOf(targets, values, calldatas, desc);
  props.set(id, { state, start, end, votes: [...votes], eta, voted: new Set() });
  const ev = gIface.getEvent("ProposalCreated");
  const enc = gIface.encodeEventLog(ev, [id, ME, targets, values, targets.map(() => ""), calldatas, start, end, desc]);
  chain.log(GOV_SN, enc.topics, enc.data, block);
  return id;
};
const ids = P.map((p, i) => created(...p, HEAD - 500 + i * 10));
// One vote on the Active proposal by someone else.
{
  const enc = gIface.encodeEventLog(gIface.getEvent("VoteCast"), [OTHER, ids[0], 1, 120n * E18, "Needed for the tUSD market."]);
  chain.log(GOV_SN, enc.topics, enc.data, HEAD - 100);
}

chain.contract(GOV_SN, GOV, handler(GOVERNOR_ABI, {
  name: () => ["hyperdrive STRK Governor"], token: () => [VOTES], timelock: () => [TL], clock: () => [NOW], CLOCK_MODE: () => ["mode=timestamp"],
  votingDelay: () => [60n], votingPeriod: () => [300n], proposalThreshold: () => [E18], quorumNumerator: () => [4n], quorumDenominator: () => [100n],
  quorum: () => [7376n * 10n ** 16n],
  state: ([id]) => [props.get(id)?.state ?? 0],
  proposalVotes: ([id]) => props.get(id).votes, proposalEta: ([id]) => [props.get(id).eta],
  hasVoted: ([id, who]) => [props.get(id).voted.has(who.toLowerCase())],
}, chain));
chain.contract(TL_SN, TL, handler(["function getMinDelay() view returns (uint256)"], { getMinDelay: () => [60n] }, chain));
chain.contract(VOTES_SN, VOTES, handler(["function VSTRK() view returns (address)", "function CLOCK_MODE() view returns (string)"], { VSTRK: () => [VSTRK], CLOCK_MODE: () => ["mode=timestamp"] }, chain));
// Morpho Blue sends fees to the timelock: a 10% fee on the market, the timelock holds 25 of its 1,000 supply shares (100 tUSD of 4,000).
chain.contract(MORPHO_SN, MORPHO, handler(MORPHO_OWNER_ABI, { owner: () => [TL], isLltvEnabled: ([v]) => [v === 77n * 10n ** 16n], feeRecipient: () => [TL],
  market: () => [4000n * E18, 1000n * E18, 0n, 0n, 0n, 10n ** 17n], position: ([, who]) => [who.toLowerCase() === TL.toLowerCase() ? 25n * E18 : 0n, 0n, 0n] }, chain));
chain.log(MORPHO_SN, [keccak256(toUtf8Bytes("CreateMarket(bytes32,(address,address,address,address,uint256))")), keccak256(coder.encode(["address", "address", "address", "address", "uint256"], MP))],
  coder.encode(["address", "address", "address", "address", "uint256"], MP), HEAD - 900);
chain.contract(PM_SN, PM, handler(POOL_MANAGER_OWNER_ABI, { owner: () => [TL], protocolFeeController: () => [addr(0n)], protocolFeesAccrued: () => [0n] }, chain));
// A vault (mock-owned-vault below): not in GOVERNED, found through the owner() in its ABI; the timelock owns it.
chain.contract(VAULT_SN, VAULT, handler(["function owner() view returns (address)"], { owner: () => [TL] }, chain));
const ERC20 = ["function symbol() view returns (string)", "function name() view returns (string)", "function decimals() view returns (uint8)", "function balanceOf(address) view returns (uint256)"];
chain.contract(TUSD_SN, TUSD, handler(ERC20, { symbol: () => ["tUSD"], name: () => ["hyperdrive Test USD"], decimals: () => [18], balanceOf: () => [20000n * E18] }, chain));
// Streams: #0 STRK to the account, running (1 h of 2 h); #1 tUSD to someone else, ended.
const streams = [
  [TL, ME, STRK, 10n ** 15n, NOW - 3600n, NOW + 3600n, 0n],
  [TL, OTHER, TUSD, 10n ** 16n, NOW - 90000n, NOW - 3600n, 864n * E18],
];
chain.contract(STREAMS_SN, STREAMS, handler(STREAMS_ABI, { count: () => [BigInt(streams.length)], streams: ([i]) => [streams[Number(i)]] }, chain));

// Sent transactions change the mock: a vote counts, a proposal is created.
chain.onExecute = (calls) => {
  for (const c of calls) {
    if (BigInt(c.contract_address) !== BigInt(GOV_SN) || c.entry_point !== "__evm_call") continue;
    const tx = gIface.parseTransaction({ data: evmData(c) });
    if (tx.name === "castVote" || tx.name === "castVoteWithReason") {
      const p = props.get(tx.args[0]);
      p.voted.add(ME);
      p.votes[Number(tx.args[1])] += 250n * E18;
      const enc = gIface.encodeEventLog(gIface.getEvent("VoteCast"), [ME, tx.args[0], tx.args[1], 250n * E18, tx.args[2] ?? ""]);
      chain.log(GOV_SN, enc.topics, enc.data, HEAD);
    }
    if (tx.name === "propose") created(tx.args[3], [...tx.args[0]], [...tx.args[2]], 0, NOW + 60n, NOW + 360n, [0n, 0n, 0n], 0n, HEAD);
  }
};
function evmData(call) {
  const felts = call.calldata.map(BigInt);
  return "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex");
}

// ---------------------------------------------------------------- site data and state

const index = JSON.parse(readFileSync(join(data, "index.json")));
const net = index.network;
index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry: REG, dev: true, value_token: F.hex64(STRK_SN) } };
const mockData = join(tmp, "mockdata");
mkdirSync(join(mockData, "contracts"), { recursive: true });
// A contract with owner() that GOVERNED does not list: the page finds it by the owner() in its ABI.
const OWNED = "mock-owned-vault";
const mb = index.contracts.find((c) => c.slug === "morpho-blue");
index.contracts.push({ ...mb, slug: OWNED, name: "Mock vault", integration: undefined });
writeFileSync(join(mockData, "contracts", `${OWNED}.json`), JSON.stringify({ ...JSON.parse(readFileSync(join(data, "contracts", "morpho-blue.json"))), slug: OWNED, name: "Mock vault",
  abi: [{ type: "function", name: "owner", inputs: [], outputs: [{ name: "", type: "address" }], stateMutability: "view" }], starknet: { address: null } }));
writeFileSync(join(mockData, "index.json"), JSON.stringify(index));
for (const f of readdirSync(join(data, "contracts")).filter((f) => f !== `${OWNED}.json`)) {
  // Morpho Blue and the PoolManager come from the mock state below, not the data.
  const c = JSON.parse(readFileSync(join(data, "contracts", f)));
  if (c && c.starknet && ["morpho-blue.json", "uniswap-v4-pool-manager.json"].includes(f)) c.starknet.address = null;
  writeFileSync(join(mockData, "contracts", f), JSON.stringify(c));
}
const stateDir = join(tmp, "state");
mkdirSync(stateDir);
const st = (s, a) => ({ address: s, evm_address: a, deploy_block: HEAD - 1000 });
writeFileSync(join(stateDir, "mock.json"), JSON.stringify({ chain_id: net, contracts: {
  "hyper-governor": st(GOV_SN, GOV), "gov-timelock": st(TL_SN, TL), "vstrk-votes": st(VOTES_SN, VOTES), "token-streams": st(STREAMS_SN, STREAMS),
  "morpho-blue": st(MORPHO_SN, MORPHO), "uniswap-v4-pool-manager": st(PM_SN, PM), "test-usd": st(TUSD_SN, TUSD), [OWNED]: st(VAULT_SN, VAULT),
} }));
const out = join(tmp, "site");
execFileSync("python3", [join(SITE, "build.py"), "--data", mockData, "--out", out, "--state", stateDir], { stdio: ["ignore", "ignore", "inherit"] });
const cfg = JSON.parse(readFileSync(join(out, "governance", "index.html"), "utf8").match(/<script type="application\/json" id="hd-app">(.*?)<\/script>/s)[1]);
assert.equal(cfg.app, "governance");
assert.equal(cfg.gov.governor.evm, GOV);
assert.equal(cfg.owned.morpho.evm, MORPHO);
assert.match(readFileSync(join(out, "apps", "index.html"), "utf8"), /href="\/governance\/"/);
assert.deepEqual(cfg.governable.filter((g) => g.known).map((g) => g.slug), ["morpho-blue", "uniswap-v4-pool-manager"]);
assert.ok(cfg.governable.some((g) => g.slug === OWNED && !g.known && g.evm === VAULT));
assert.match(readFileSync(join(out, "apps", "governance", "index.html"), "utf8"), /location\.replace\("\/governance\/" \+ location\.search \+ location\.hash\)/);
assert.ok(!readFileSync(join(out, "sitemap.xml"), "utf8").includes("/apps/governance/"));
// The protocol directory's protocols for the builder: Morpho with its contracts (the read an "Accept" calls) and fee setter; 0xSplits is not deployed.
const morphoP = cfg.protocols.find((x) => x.key === "morpho");
assert.ok(morphoP, "Morpho in cfg.protocols");
assert.equal(morphoP.contracts[0].evm, MORPHO);
assert.equal(morphoP.contracts[0].noop, "owner()");
assert.deepEqual(morphoP.fees.map((f) => [f.slug, f.fn]).filter(([s]) => s === "morpho-blue"), [["morpho-blue", "setFeeRecipient(address)"]]);
assert.equal(cfg.splits, null);
for (const page of ["protocols", "teams"]) assert.ok(existsSync(join(out, page, "index.html")), `/${page}/ built`);
assert.match(readFileSync(join(out, "sitemap.xml"), "utf8"), /\/protocols\/[\s\S]*\/teams\//);
ok("build.py: /governance/ from registry state (Governor, timelock, votes, streams, Morpho Blue, PoolManager, tUSD); governable contracts (GOVERNED and every deployed owner()); /apps/ links it; /apps/governance/ is a redirect outside the sitemap");

// ---------------------------------------------------------------- browser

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

async function open(hash = "", width = 1440, path = "/governance/") {
  const page = await browser.newPage({ viewport: { width, height: 900 } });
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
  await page.goto(`${base}${path}${hash}`);
  // On a timeout, show what the page says.
  const wait = page.waitForSelector.bind(page);
  page.waitForSelector = (sel, o) => wait(sel, { timeout: 15000, ...o }).catch(async (e) => {
    console.error(`page text at the timeout (${sel}):\n${await page.locator("body").innerText().catch(() => "")}\n${errors.join("\n")}`);
    throw e;
  });
  return page;
}
async function connect(page) {
  await page.click("#app-wallet button:has-text('Connect wallet')");
  await page.click("#app-wallet .wbtn.dev");
  await page.waitForSelector("#app-wallet .dot.ok");
}
const shot = async (page, name) => { if (shots) await snap(page, shots, name); };
/// The one wallet transaction an action sends; returns its Starknet calls.
async function oneTx(page, before, okCount) {
  await page.waitForFunction((k) => document.querySelectorAll(".txlist .pill.ok").length >= k, okCount, { timeout: 20000 });
  assert.equal(chain.sent.length, before + 1, "exactly one wallet transaction");
  return chain.sent.at(-1);
}
const lc = (xs) => [...xs].map((x) => String(x).toLowerCase());
const govCall = (c) => {
  assert.equal(BigInt(c.contract_address), BigInt(GOV_SN));
  return gIface.parseTransaction({ data: evmData(c) });
};

// Overview before and after connecting.
let p = await open();
await p.waitForSelector(".gprop");
let text = await p.locator("#app-main").innerText();
assert.match(text, /73\.76 votes now \(4% of vSTRK supply\)/);
assert.match(text, /1 min/); // voting delay 60 s
assert.match(text, /Enable LLTV 91\.5% on Morpho Blue/);
assert.match(text, /Who can vote\s+Anyone with delegated vSTRK. Three steps:\s+1?\s*Lock STRK/);
assert.equal(await p.locator(".apanel", { hasText: "Who can vote" }).locator("button:has-text('Connect wallet to see your votes')").count(), 1);
assert.match(await p.locator("tr", { hasText: "Morpho Blue" }).first().innerText(), /the timelock/);
assert.match(text, /5,000 STRK/);
assert.match(text, /20,000 tUSD/);
assert.doesNotMatch(text, /\bnull\b|undefined|NaN/);
ok("overview: quorum 73.76 votes (4% of vSTRK), parameters, the Active proposal, treasury 5,000 STRK and 20,000 tUSD, Morpho Blue owned by the timelock");
// The landing numbers, read live: vSTRK total_supply, quorum, proposals (1 Active of 5), contracts the timelock owns (owner() reads), treasury STRK.
await p.waitForSelector("#gov-numbers.filled [data-k='governed']:not([hidden])");
const nums = Object.fromEntries(await p.locator("#gov-numbers [data-k]").evaluateAll((els) => els.map((el) => [el.dataset.k, el.hidden ? null : el.innerText.replace(/\s+/g, " ")])));
assert.deepEqual(nums, {
  vstrk: "1,844 vSTRK locked: the STRK that can vote", quorum: "73.76 votes for quorum (4% of vSTRK)", proposals: "1 proposal open for voting, 5 in all",
  governed: "3 contracts owned by the timelock", treasury: "5,000 STRK in the treasury (timelock)",
});
assert.equal(await p.locator("nav.main a[href='/governance/'][aria-current=page]").count(), 1);
assert.equal(await p.locator(".ghero a.btn.primary[href='#/delegate']").innerText(), "Lock STRK and delegate");
// What governance controls: GOVERNED rows with their owner functions, the vault found by its owner(), the Governor's own settings.
const controls = p.locator("#gcontrols");
assert.match(await controls.locator("#gc-morpho-blue").innerText(), /enableLltv[\s\S]*setFeeRecipient[\s\S]*the timelock: changes need a proposal/);
assert.match(await controls.locator("#gc-uniswap-v4-pool-manager").innerText(), /Uniswap v4 PoolManager[\s\S]*setProtocolFeeController/);
assert.match(await controls.locator(`#gc-${OWNED}`).innerText(), /Every owner-only function[\s\S]*the timelock/);
assert.match(await controls.locator("#gc-hyper-governor").innerText(), /updateQuorumNumerator/);
// Protocol fees: Morpho's fee recipient is the timelock; the market's 10% fee and the 100 tUSD the timelock holds in it.
const fees = await p.locator(".apanel:has(h2:text-is('Protocol fees'))").innerText();
assert.match(fees, /fee recipient:\s+GovTimelock[\s\S]*the timelock/);
assert.doesNotMatch(fees, /Accrued/);
assert.match(fees, /10%[\s\S]*100 tUSD/);
assert.match(fees, /protocol fee controller: not set/);
ok("landing: live numbers (1,844 vSTRK, quorum 73.76, 1 of 5 proposals open, 3 contracts owned by the timelock, 5,000 STRK); nav Governance current; controls table from owner() reads (GOVERNED, a discovered vault, the Governor); fees: recipient, market fee, timelock's 100 tUSD");
await connect(p);
await p.waitForSelector(".tile:has-text('Your voting power')");
const you = await p.locator(".apanel", { hasText: "Your votes" }).innerText();
assert.match(you, /250 votes/);
assert.match(you, /yourself/);
assert.match(you, /1,000 STRK/);
ok("overview: voting power 250 and delegate (yourself) from vSTRK get_votes / delegates over starknet_call, STRK balance");
await shot(p, "overview-desktop");
await compactLayouts(p, "overview-desktop");
// The governed contracts link to their registry pages and apps; the owner is named.
const gov = p.locator("#gcontrols");
// The app link needs Morpho Blue's ABI in the site data (sample data has none); the contract page link is always there.
assert.ok(await gov.locator("#gc-morpho-blue a[href='/contracts/morpho-blue/']").count() === 1);
if (cfg.governable.find((g) => g.slug === "morpho-blue").app) assert.equal(await gov.locator("#gc-morpho-blue a[href='/apps/morpho/']").count(), 1);
// Five tabs in one row at 360 px (no sideways scrolling).
for (const w of [360, 390]) {
  await p.setViewportSize({ width: w, height: 800 });
  await p.waitForTimeout(100);
  const tabs = await p.evaluate(() => { const n = document.querySelector(".gtabs"); return [n.scrollWidth, n.clientWidth]; });
  assert.ok(tabs[0] <= tabs[1], `${w} px: the governance tab row scrolls (${tabs[0]} > ${tabs[1]})`);
}
await p.setViewportSize({ width: 1440, height: 900 });
ok("overview: governed contracts link to their apps; the five tabs fit one row at 360 and 390 px");
await p.close();

p = await open("#/proposals");
await p.waitForSelector(".gprop");
assert.equal(await p.locator(".gprop").count(), 5);
const states = await p.locator(".gprop .gstate").allInnerTexts();
assert.deepEqual([...states].sort(), ["Active", "Defeated", "Pending", "Queued", "Succeeded"]);
assert.match(await p.locator(".gprop", { hasText: "10% fee" }).innerText(), /quorum not reached, not more For than Against/);
assert.match(await p.locator(".gprop", { hasText: "Cancel stream" }).innerText(), /Voting starts in 30 s/);
ok("proposals: 5 from ProposalCreated logs with state(): Active, Succeeded, Queued, Defeated (with the reason), Pending (with the countdown)");
await shot(p, "proposals-desktop");
await compactLayouts(p, "proposals-desktop");
await p.close();

// Vote on the Active proposal.
p = await open(`#/proposal/${ids[0]}`);
await connect(p);
await p.waitForSelector(".gaction");
text = await p.locator("#app-main").innerText();
assert.match(text, /Allow Morpho Blue markets with a liquidation LTV of 91\.5%/);
assert.match(text, /enableLltv/);
assert.match(text, /Needed for the tUSD market/);
assert.match(text, /Quorum: 125 of 73\.76 votes \(reached\)/);
assert.match(text, /120 · 88\.89%/);
assert.match(text, /Proposal 1 · proposed by/);
// Human first: the action headline is visible, arguments and calldata wait behind a disclosure.
assert.equal(await p.locator(".gaction .gact-t").first().innerText(), "Allow Morpho Blue markets with a liquidation LTV of 91.5%.");
assert.equal(await p.locator(".gaction details.rawd").first().getAttribute("open"), null);
// The lifecycle: created (with its tx), voting opened, voting closes (current), queued, executed.
const life = await p.locator(".gtime li b").allInnerTexts();
assert.deepEqual(life, ["Created", "Voting opened", "Voting closes", "Queued", "Executed"]);
assert.equal(await p.locator(".gtime li.cur b").innerText(), "Voting closes");
assert.match(await p.locator(".gtime li").first().innerText(), /UTC, block 19,399,500/);
// 1440 px: the description and actions on the left, the vote, results and status in a right column.
const [mainB, sideB] = await Promise.all([".gdetail > .gcol:first-child", ".gdetail > .gside"].map((s) => p.locator(s).boundingBox()));
assert.ok(sideB.x >= mainB.x + mainB.width && sideB.width >= 300 && mainB.width > sideB.width, "two columns at 1440 px");
await p.waitForSelector(".gchoice");
await p.locator(".gchoice", { hasText: "Against" }).click();
await p.fill(".gside textarea", "Too high for STRK collateral.");
let before = chain.sent.length;
await p.click("button:has-text('Cast vote')");
// A vote is final: the page asks first.
await p.waitForSelector("dialog.hdconfirm[open]");
assert.match(await p.locator("dialog.hdconfirm").innerText(), /Vote Against on proposal[\s\S]*cannot be changed/);
assert.equal(chain.sent.length, before, "nothing sent before the confirmation");
await p.click("dialog.hdconfirm button.primary");
let sent = await oneTx(p, before, 1);
let tx = govCall(sent[0]);
assert.equal(tx.name, "castVoteWithReason");
assert.equal(tx.args[0], ids[0]);
assert.equal(tx.args[1], 0n);
assert.equal(tx.args[2], "Too high for STRK collateral.");
await p.waitForSelector("text=You voted Against with 250 votes");
ok("proposal: actions decoded (Morpho enableLltv 91.5%), results and quorum; voting Against with a reason is one transaction, Governor.castVoteWithReason(id, 0, reason); then \"You voted Against\"");
await shot(p, "proposal-active-desktop");
await compactLayouts(p, "proposal-active-desktop");
await p.close();

// Queue the Succeeded one, execute the Queued one.
p = await open(`#/proposal/${ids[1]}`);
await connect(p);
await p.waitForSelector(".gaction");
text = await p.locator("#app-main").innerText();
assert.match(text, /Allow TokenStreams to take up to 1,000 STRK from the timelock/);
assert.match(text, /Stream 999\.999999 STRK to 0x0000…4999 over 30 d \(33\.333333 STRK per day\)/);
before = chain.sent.length;
await p.click("button:text-is('Queue')");
sent = await oneTx(p, before, 1);
tx = govCall(sent[0]);
assert.equal(tx.name, "queue");
assert.deepEqual(lc(tx.args[0]), lc(P[1][1]));
assert.equal(tx.args[3], textHash(P[1][0]));
ok("proposal: STRK approve and TokenStreams.create decoded (amount, recipient, duration); Queue sends Governor.queue(targets, values, calldatas, keccak(description))");
await p.close();

p = await open(`#/proposal/${ids[2]}`);
await connect(p);
await p.waitForSelector("button:text-is('Execute')");
assert.ok(!(await p.locator("button:text-is('Execute')").isDisabled()));
before = chain.sent.length;
await p.click("button:text-is('Execute')");
sent = await oneTx(p, before, 1);
tx = govCall(sent[0]);
assert.equal(tx.name, "execute");
assert.equal(tx.args[2][0], P[2][2][0]);
ok("proposal: a Queued proposal past its eta offers Execute: Governor.execute(...)");
await p.close();

// Lock and delegate (a native Starknet call on STRK).
p = await open("#/delegate");
await connect(p);
await p.waitForSelector(".tile:has-text('Locked (vSTRK)')");
const lock = p.locator(".aforms .apanel", { hasText: "Lock STRK and delegate" });
await lock.locator("input").first().fill("10");
before = chain.sent.length;
await lock.locator("button:has-text('Lock and delegate')").click();
sent = await oneTx(p, before, 1);
assert.equal(sent.length, 1);
assert.equal(BigInt(sent[0].contract_address), STRK_SN);
assert.equal(sent[0].entry_point, "lock_and_delegate");
assert.deepEqual(sent[0].calldata.map(BigInt), [BigInt(ACCOUNT), 10n * E18, 0n]);
assert.match(await p.locator(".txlist .tx").first().innerText(), /STRK\.lock_and_delegate\(you, 10 STRK\)/);
ok("lock and delegate: one Starknet transaction, STRK.lock_and_delegate(your account, 10e18 as u256)");
await shot(p, "delegate-desktop");
await compactLayouts(p, "delegate-desktop");
await p.close();

// New proposal from a template.
p = await open("#/new");
await connect(p);
await p.waitForSelector("text=You have 250 votes");
await p.fill("input[placeholder='Enable LLTV 91.5% on Morpho Blue']", "Enable LLTV 86% on Morpho Blue");
await p.fill("textarea.gta", "For a TWETH market.");
await p.selectOption("select[aria-label='Template']", "lltv");
await p.click("button:has-text('Add action')");
await p.fill(".gaction-card input", "86");
await p.waitForSelector(".gaction-card .gaction:has-text('86%')");
before = chain.sent.length;
await p.click("button:has-text('Submit proposal')");
sent = await oneTx(p, before, 1);
tx = govCall(sent[0]);
assert.equal(tx.name, "propose");
assert.deepEqual(lc(tx.args[0]), lc([MORPHO]));
assert.equal(tx.args[2][0], mIface.encodeFunctionData("enableLltv", [86n * 10n ** 16n]));
assert.equal(tx.args[3], "# Enable LLTV 86% on Morpho Blue\n\nFor a TWETH market.");
await p.waitForSelector(".gptitle:has-text('Enable LLTV 86% on Morpho Blue')");
ok("new proposal: the LLTV template encodes Morpho enableLltv(86e16); Submit is one Governor.propose; the page opens the new proposal");
await p.close();

// Streams: withdraw yours, propose cancelling one.
p = await open("#/streams");
await connect(p);
await p.waitForSelector("tr:has-text('#0')");
const row0 = await p.locator("tbody tr", { hasText: "#0" }).innerText();
assert.match(row0, /86\.4 STRK \/ day/);
assert.match(row0, /Streaming/);
assert.match(await p.locator("tbody tr", { hasText: "#1" }).innerText(), /Ended/);
await shot(p, "streams-desktop");
await compactLayouts(p, "streams-desktop");
before = chain.sent.length;
await p.click("tr:has-text('#0') button:has-text('Withdraw')");
sent = await oneTx(p, before, 1);
assert.equal(BigInt(sent[0].contract_address), BigInt(STREAMS_SN));
assert.equal(sIface.parseTransaction({ data: evmData(sent[0]) }).name, "withdraw");
ok("streams: rate per day, status, withdraw for the recipient is TokenStreams.withdraw(0)");
await p.click("tr:has-text('#0') a:has-text('Propose cancel')");
await p.waitForSelector(".gaction-card .gaction:has-text('Stop stream #0')");
before = chain.sent.length;
await p.click("button:has-text('Submit proposal')");
sent = await oneTx(p, before, 2);
tx = govCall(sent[0]);
assert.equal(tx.name, "propose");
assert.deepEqual(lc(tx.args[0]), lc([STREAMS]));
assert.equal(tx.args[2][0], sIface.encodeFunctionData("cancel", [0n]));
ok("streams: \"Propose cancel\" opens the builder with TokenStreams.cancel(0) and submits it as a proposal");
await p.close();

// Stream template: two actions.
p = await open("#/new?template=stream");
await connect(p);
await p.waitForSelector(".gaction-card");
const card = p.locator(".gaction-card");
await card.locator("input").nth(0).fill(OTHER);
await card.locator("input").nth(1).fill("100");
await card.locator("input").nth(2).fill("10");
await p.waitForSelector(".gaction-card .gaction:has-text('Stream')");
assert.match(await card.innerText(), /per second/);
before = chain.sent.length;
await p.click("button:has-text('Submit proposal')");
sent = await oneTx(p, before, 1);
tx = govCall(sent[0]);
assert.deepEqual(lc(tx.args[0]), lc([STRK, STREAMS]));
const appr = tIface.parseTransaction({ data: tx.args[2][0] }), cr = sIface.parseTransaction({ data: tx.args[2][1] });
const rate = (100n * E18) / 864000n;
assert.equal(appr.args[1], rate * 864000n);
assert.deepEqual(lc([cr.args[0], cr.args[1], cr.args[2], cr.args[3]]), lc([OTHER, STRK, rate, 864000n]));
ok("new proposal: the stream template is STRK.approve(TokenStreams, rate * duration) then TokenStreams.create(recipient, STRK, rate, 10 days)");
await p.close();

// A plan for a protocol: "Propose a plan" opens the builder with "Accept a protocol" for Morpho and the terms outline;
// a fee recipient and a TokenStream are bundled into the same proposal.
p = await open("#/new?protocol=morpho");
await connect(p);
await p.waitForSelector(".gaction-card .gaction:has-text('Read owner() of Morpho Blue')");
assert.equal(await p.inputValue("input[placeholder='Enable LLTV 91.5% on Morpho Blue']"), "Plan for Morpho");
assert.match(await p.inputValue("textarea.gta"), /^Proposer: [\s\S]*Terms: [\s\S]*Discussion: /);
assert.match(await p.locator(".gaction-card").first().innerText(), /a read that changes nothing[\s\S]*links the proposal to Morpho/);
await p.selectOption("select[aria-label='Template']", "feeTo");
await p.click("button:has-text('Add action')");
const feeCard = p.locator(".gaction-card").nth(1);
assert.match(await feeCard.locator("select").first().locator("option:checked").innerText(), /Morpho Blue: setFeeRecipient/);
assert.equal(await feeCard.locator("option[value=split]").isDisabled(), true);
assert.match(await feeCard.innerText(), /0xSplits v2 split needs 0xSplits deployed[\s\S]*not deployed yet/);
await feeCard.locator("input").first().fill(OTHER);
await p.waitForSelector(".gaction-card .gaction:has-text('Send Morpho Blue protocol fees to')");
await p.selectOption("select[aria-label='Template']", "stream");
await p.click("button:has-text('Add action')");
const streamCard = p.locator(".gaction-card").nth(2);
await streamCard.locator("input").nth(0).fill(OTHER);
await streamCard.locator("input").nth(1).fill("300");
await streamCard.locator("input").nth(2).fill("30");
await p.waitForSelector(".gaction-card .gaction:has-text('Stream')");
await shot(p, "plan-desktop");
before = chain.sent.length;
await p.click("button:has-text('Submit proposal')");
sent = await oneTx(p, before, 1);
tx = govCall(sent[0]);
assert.equal(tx.name, "propose");
assert.deepEqual(lc(tx.args[0]), lc([MORPHO, MORPHO, STRK, STREAMS]));
assert.equal(tx.args[2][0], mIface.encodeFunctionData("owner", []));
assert.equal(tx.args[2][1], mIface.encodeFunctionData("setFeeRecipient", [OTHER]));
assert.equal(tIface.parseTransaction({ data: tx.args[2][2] }).name, "approve");
assert.equal(sIface.parseTransaction({ data: tx.args[2][3] }).name, "create");
assert.match(tx.args[3], /^# Plan for Morpho\n\nProposer: /);
ok("plan: #/new?protocol=morpho starts with Accept (Morpho Blue owner(), a read) and the terms outline; Set a fee recipient (0xSplits option disabled: not deployed) and a TokenStream bundle into one Governor.propose with 4 actions");
await p.close();

// The protocol directory: owners read live, proposals matched by their targets (active or passed listed, the rest counted).
p = await open("", 1440, "/protocols/");
await p.waitForSelector("[data-proposals='morpho'] .pplist");
const mp = await p.locator("#p-morpho").innerText();
assert.match(mp, /Active\s+Enable LLTV 91\.5% on Morpho Blue/);
assert.match(mp, /Pending\s+Plan for Morpho/);
assert.doesNotMatch(mp, /10% fee on the STRK/);
assert.match(mp, /1 other canceled, defeated or expired/);
assert.equal(await p.locator("#p-morpho a.btn:has-text('Propose a plan')").getAttribute("href"), "/governance/#/new?protocol=morpho");
await p.waitForSelector("[data-owner='morpho-blue'] a");
assert.equal(await p.locator("[data-owner='morpho-blue']").innerText(), "GovTimelock");
assert.match(await p.locator("[data-owner-sum='morpho']").innerText(), /GovTimelock owns/);
assert.match(await p.locator("#p-uniswap-v4").innerText(), /Queued\s+Set the Uniswap v4 protocol fee controller/);
const plink = await p.locator("[data-proposals='morpho'] a", { hasText: "Plan for Morpho" }).getAttribute("href");
assert.match(plink, /^\/governance\/#\/proposal\/\d+$/);
if (index.contracts.some((c) => c.license)) {
  // Licenses (hdreg site data): Uniswap v4's PoolManager is BUSL-1.1 until its change date.
  assert.match(await p.locator("#p-uniswap-v4 dl.pfacts").innerText(), /BUSL-1\.1[\s\S]*non-production use \(Sepolia is a testnet\)\. Production use needs the licensor's grant or waits until 2027-06-15/);
}
await shot(p, "protocols-desktop");
await headerLayout(p, "/protocols/");
await p.close();
ok("/protocols/: Morpho lists its Active and the new Pending proposal (targets include Morpho Blue), counts the Defeated one; Uniswap v4 its Queued one; owner() of Morpho Blue is GovTimelock; Propose a plan links the builder");

// Home: the three steps under the hero, with the timelock's contracts and the proposals read live.
p = await open("", 1440, "/");
await p.waitForSelector(".pflow [data-flow='governed']:not([hidden])");
const flow = await p.locator(".pflow").innerText();
assert.match(flow, /Ported[\s\S]*Owned by STRK[\s\S]*3 contracts owned by the timelock[\s\S]*Open for proposals[\s\S]*\d+ proposals, 1 open for voting/);
assert.equal(await p.locator(".pflow a[href='/teams/']").count(), 1);
await p.close();
ok("home: Ported, Owned by STRK (3 contracts owned by the timelock, live), Open for proposals (proposal count, live) with links to /protocols/ and /teams/");

if (index.contracts.some((c) => c.license)) {
  p = await open("", 1440, "/contracts/uniswap-v4-pool-manager/");
  const lr = await p.locator("#license").innerText();
  assert.match(lr, /License\s+BUSL-1\.1/);
  assert.match(lr, /Business Source License 1\.1: non-production use \(Sepolia is a testnet\)\. Production use needs the licensor's grant or waits until 2027-06-15\./);
  assert.match(lr, /Universal Navigation Inc\./);
  assert.equal(await p.locator("#license a:has-text('License text')").getAttribute("href"), "https://github.com/Uniswap/v4-core/blob/main/licenses/BUSL_LICENSE");
  await p.close();
  p = await open("", 1440, "/teams/");
  assert.match(await p.locator("main").innerText(), /needs the licensor's permission until the change date[\s\S]*it is the licensor/);
  assert.ok(await p.locator(".lictable tr", { hasText: "PoolManager" }).count() >= 1);
  await headerLayout(p, "/teams/");
  await p.close();
  ok("licenses: the PoolManager page's license row (BUSL-1.1, the one-line note, licensor, license text); /teams/ lists the business-licensed contracts");
}

// Old URLs: /apps/governance/ with a hash route lands on the same route under /governance/.
p = await open(`#/proposal/${ids[0]}`, 1440, "/apps/governance/");
await p.waitForSelector(".gaction");
assert.equal(new URL(p.url()).pathname, "/governance/");
assert.equal(new URL(p.url()).hash, `#/proposal/${ids[0]}`);
assert.ok(await p.locator(".ghero").isHidden(), "the landing numbers stay on the overview");
await p.close();
p = await open("?connect", 1440, "/apps/governance/");
await p.waitForSelector(".gprop");
assert.equal(new URL(p.url()).pathname + new URL(p.url()).search, "/governance/?connect");
await p.close();
ok("redirect: /apps/governance/#/proposal/<id> opens /governance/#/proposal/<id>; the query string is kept");

// Contract page badge: Morpho Blue is governed; the badge opens the controls table on its row.
p = await open("", 1440, "/contracts/morpho-blue/");
const badge = p.locator(".chead a.govbadge");
assert.equal(await badge.innerText(), "Governed by STRK holders");
assert.equal(await badge.getAttribute("href"), "/governance/#/controls/morpho-blue");
assert.match(await p.locator(".callout.gov").innerText(), /enableLltv[\s\S]*setFee/);
await badge.click();
await p.waitForSelector("#gc-morpho-blue.sel");
assert.equal(new URL(p.url()).pathname, "/governance/");
const rowTop = await p.locator("#gc-morpho-blue").evaluate((el) => el.getBoundingClientRect().top);
assert.ok(rowTop >= -1 && rowTop < 900, `the governed row is in view (${rowTop})`);
await shot(p, "controls-desktop");
await p.close();
p = await open("", 1440, "/contracts/seaport-1-6/");
assert.equal(await p.locator("a.govbadge").count(), 0);
await p.close();
ok("contract pages: Morpho Blue has the \"Governed by STRK holders\" badge and its owner functions; the badge opens /governance/#/controls/morpho-blue on the highlighted row; Seaport has none");

// Home: the governance band after the hero, numbers from the mock chain.
p = await open("", 1440, "/");
await p.waitForSelector(".govband #gov-numbers.filled [data-k='governed']:not([hidden])");
const band = await p.locator(".govband").innerText();
assert.match(band, /Governed by STRK holders/);
assert.match(band, /1,844\s+vSTRK locked/);
assert.match(band, /73\.76\s+votes for quorum/);
assert.match(band, /3\s+contracts owned by the timelock/);
assert.equal(await p.locator(".govband [data-k='treasury']").count(), 0);
const order = await p.evaluate(() => [...document.querySelectorAll("main > section")].map((s) => s.className));
assert.equal(order.indexOf("block govband"), 1, `the band follows the hero: ${order}`);
await shot(p, "home-band-desktop");
await compactLayouts(p, "home-band-desktop");
await p.close();
ok("home: the governance band right after the hero with live vSTRK, quorum and governed counts, Vote and Delegate STRK links");

// Mobile.
if (shots) {
  for (const [hash, name] of [["", "overview"], [`#/proposal/${ids[0]}`, "proposal-active"], ["#/streams", "streams"], ["#/new?template=stream", "new"], ["#/delegate", "delegate"]]) {
    p = await open(hash, 390);
    await connect(p);
    await p.waitForSelector(".gview > :not(p.faint)");
    await p.waitForTimeout(400);
    await shot(p, `${name}-mobile`);
    await p.close();
  }
}

await browser.close();
srv.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
