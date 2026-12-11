// Browser tests of the EAS app (/apps/eas/) against test/mockchain.mjs.
// EAS and SchemaRegistry are JS models of the deployed v0.26 sources (the
// same checks, errors, UIDs and events), an ENS registry and resolver
// resolve one name, and every wallet transaction the page sends is decoded,
// checked, applied, and read back through the page. A call that would
// revert on chain reverts here (starknet_estimateFee fails; state restored).
//
//   node test/eas-e2e.mjs [site data dir] [--shots DIR]
//
// World: EAS's naming schema (#1), "uint256 score,string comment" (#2,
// revocable, named "Rating"), "bool member" (#3, not revocable). Another
// account made 4 attestations: a Rating to the test account, a Rating it
// revoked, the name of #2, a membership. One timestamp.

import { chromium } from "playwright-core";
import { snap, compactLayouts, desktopLayout } from "./layout.mjs";
import { axeCheck } from "./axe.mjs";
import assert from "node:assert/strict";
import * as fs from "node:fs";
import { mkdtempSync, mkdirSync, writeFileSync, rmSync, readFileSync, existsSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { Interface, getAddress, toBeHex, ZeroAddress, ZeroHash, namehash, keccak256, toUtf8Bytes } from "ethers";
import { MockChain, handler } from "./mockchain.mjs";
import { serveSite, txModels, evmCallsOf, openPage, connect, mockData } from "./apptest.mjs";
import * as L from "../src/apps/eas-lib.js";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const shots = args.includes("--shots") ? args[args.indexOf("--shots") + 1] : null;
const data = args.find((a, i) => !a.startsWith("--") && args[i - 1] !== "--shots") || join(SITE, "sample-data");
if (shots) mkdirSync(shots, { recursive: true });
const tmp = mkdtempSync(join(tmpdir(), "hd-eas-"));
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

const REG = "0x" + "77".repeat(31);
const ACCOUNT = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const ME = getAddress("0x" + (BigInt(ACCOUNT) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0"));
const HEAD = 19400000, DAY = 86400n;
const addr = (k) => getAddress("0x" + k.toString(16).padStart(40, "0"));
const sn = (k) => "0x" + (0x5n << 248n | BigInt(k)).toString(16);
const lc = (a) => String(a).toLowerCase();
const OTHER = addr(0xa11cen), ALICE = addr(0xa1ce5n);
const EAS = addr(0xea5001n), SREG = addr(0xea5002n), ENSR = addr(0xe5001n), RES = addr(0xe5002n);
const SNOF = new Map([[EAS, 0xea5001n], [SREG, 0xea5002n], [ENSR, 0xe5001n], [RES, 0xe5002n]]);
const snOf = (a) => sn(SNOF.get(getAddress(a)));

const dataDir = join(tmp, "data");
const NET = mockData(data, dataDir, { registry: REG, slugs: ["eas", "eas-schema-registry", "ens-registry"],
  catalog: [["eas", "EAS", "Ethereum Attestation Service"], ["eas-schema-registry", "SchemaRegistry", "Ethereum Attestation Service"]] }, fs);
function stateDir(name, parts) {
  const dir = join(tmp, name);
  mkdirSync(dir);
  const st = (a) => ({ address: snOf(a), evm_address: a, deploy_block: HEAD - 1000 });
  const all = { eas: st(EAS), "eas-schema-registry": st(SREG), "ens-registry": st(ENSR), "ens-public-resolver": st(RES) };
  writeFileSync(join(dir, "mock.json"), JSON.stringify({ chain_id: NET, contracts: Object.fromEntries(parts.map((k) => [k, all[k]])) }));
  return dir;
}

// ---------------------------------------------------------------- the models

let W = { now: 1765000000n, schemas: new Map(), atts: new Map(), ts: new Map() };
const snapshot = () => structuredClone(W);
const restore = (s) => { W = s; };
const EI = new Interface(L.EAS_ABI), RI = new Interface(L.REGISTRY_ABI);
const fail = (iface, name) => { throw { revert: iface.encodeErrorResult(name, []) }; };

function apply(sender, toAlias, data, emit) {
  const to = getAddress(toBeHex(toAlias, 20));
  if (to === SREG) {
    const p = RI.parseTransaction({ data });
    const [schema, resolver, revocable] = p.args;
    const uid = L.schemaUid(schema, resolver, revocable);
    if (W.schemas.has(uid)) fail(RI, "AlreadyExists");
    W.schemas.set(uid, { uid, resolver: getAddress(resolver), revocable, schema });
    const l = RI.encodeEventLog("Registered", [uid, sender]);
    emit(snOf(SREG), l.topics, l.data);
    return;
  }
  if (to !== EAS) throw { revert: "0x" };
  const p = EI.parseTransaction({ data });
  if (p.name === "attest") {
    const [schema, d] = p.args[0];
    const [recipient, expirationTime, revocable, refUID, bytes] = d;
    const s = W.schemas.get(schema);
    if (!s) fail(EI, "InvalidSchema");
    if (expirationTime !== 0n && expirationTime <= W.now) fail(EI, "InvalidExpirationTime");
    if (!s.revocable && revocable) fail(EI, "Irrevocable");
    const a = { schema, recipient: getAddress(recipient), attester: getAddress(sender), time: W.now, expirationTime, revocationTime: 0n, revocable, refUID, data: bytes };
    let bump = 0, uid;
    do uid = L.attestationUid(a, bump++); while (W.atts.has(uid));
    if (refUID !== ZeroHash && !W.atts.has(refUID)) fail(EI, "NotFound");
    W.atts.set(uid, { ...a, uid });
    const l = EI.encodeEventLog("Attested", [recipient, sender, uid, schema]);
    emit(snOf(EAS), l.topics, l.data);
    return;
  }
  if (p.name === "revoke") {
    const [schema, [uid]] = p.args[0];
    const a = W.atts.get(uid);
    if (!a) fail(EI, "NotFound");
    if (a.schema !== schema) fail(EI, "InvalidSchema");
    if (lc(a.attester) !== lc(sender)) fail(EI, "AccessDenied");
    if (!a.revocable) fail(EI, "Irrevocable");
    if (a.revocationTime) fail(EI, "AlreadyRevoked");
    a.revocationTime = W.now;
    const l = EI.encodeEventLog("Revoked", [a.recipient, sender, uid, schema]);
    emit(snOf(EAS), l.topics, l.data);
    return;
  }
  if (p.name === "timestamp") {
    const k = p.args[0];
    if (W.ts.has(k)) fail(EI, "AlreadyTimestamped");
    W.ts.set(k, W.now);
    const l = EI.encodeEventLog("Timestamped", [k, W.now]);
    emit(snOf(EAS), l.topics, l.data);
    return;
  }
  throw { revert: "0x" };
}

const chain = new MockChain({ registry: REG, head: HEAD });
chain.account = ACCOUNT;
txModels(chain, { apply, snapshot, restore, sender: ME });
const ATT = (a) => [a.uid, a.schema, a.time, a.expirationTime, a.revocationTime, a.refUID, a.recipient, a.attester, a.revocable, a.data];
chain.contract(snOf(EAS), EAS, handler(L.EAS_ABI.filter((x) => x.includes(" view ")), {
  getAttestation: ([u]) => [W.atts.has(u) ? ATT(W.atts.get(u)) : [ZeroHash, ZeroHash, 0n, 0n, 0n, ZeroHash, ZeroAddress, ZeroAddress, false, "0x"]],
  isAttestationValid: ([u]) => [W.atts.has(u)],
  getTimestamp: ([k]) => [W.ts.get(k) ?? 0n],
  getSchemaRegistry: () => [SREG],
  VERSION: () => ["0.26"],
}, chain));
chain.contract(snOf(SREG), SREG, handler(L.REGISTRY_ABI.filter((x) => x.includes(" view ")), {
  getSchema: ([u]) => { const s = W.schemas.get(u); return [s ? [s.uid, s.resolver, s.revocable, s.schema] : [ZeroHash, ZeroAddress, false, ""]]; },
}, chain));
const ALICE_NODE = namehash("alice.eth");
chain.contract(snOf(ENSR), ENSR, handler(["function resolver(bytes32) view returns (address)"], { resolver: ([nd]) => [nd === ALICE_NODE ? RES : ZeroAddress] }, chain));
chain.contract(snOf(RES), RES, handler(["function addr(bytes32) view returns (address)"], { addr: ([nd]) => [nd === ALICE_NODE ? ALICE : ZeroAddress] }, chain));
const answer0 = chain.answer.bind(chain);
chain.answer = (m, p) => (m === "starknet_getBlockWithTxHashes" ? { ...answer0(m, p), timestamp: Number(W.now) } : answer0(m, p));

// Seed, as transactions of OTHER in older blocks.
const seed = (to, iface, fn, a, from = OTHER) => apply(from, BigInt(to), iface.encodeFunctionData(fn, a), (s, t, d) => chain.log(s, t, d, HEAD - 500 + chain.events.length));
const SCORE = "uint256 score,string comment", MEMBER = "bool member";
seed(SREG, RI, "register", [L.NAME_SCHEMA, ZeroAddress, true]);
seed(SREG, RI, "register", [SCORE, ZeroAddress, true]);
seed(SREG, RI, "register", [MEMBER, ZeroAddress, false]);
const S2 = L.schemaUid(SCORE, ZeroAddress, true), S3 = L.schemaUid(MEMBER, ZeroAddress, false);
const att = (schema, recipient, fields, vals, revocable = true) => {
  seed(EAS, EI, "attest", [{ schema, data: { recipient, expirationTime: 0n, revocable, refUID: ZeroHash, data: L.encodeData(L.parseSchema(fields), vals), value: 0n } }]);
  W.now += 60n;
  return [...W.atts.keys()].at(-1);
};
const A1 = att(S2, ME, SCORE, [9n, "great work"]);
const A2 = att(S2, ALICE, SCORE, [2n, "retracted"]);
seed(EAS, EI, "revoke", [{ schema: S2, data: { uid: A2, value: 0n } }]);
att(L.NAME_SCHEMA_UID, ZeroAddress, L.NAME_SCHEMA, [S2, "Rating"]);
const A4 = att(S3, ME, MEMBER, [true], false);
seed(EAS, EI, "timestamp", [keccak256(toUtf8Bytes("release v1"))]);
W.now += DAY;

// ---------------------------------------------------------------- site and browser

const site = await serveSite({ data: dataDir, state: stateDir("state", ["eas", "eas-schema-registry", "ens-registry", "ens-public-resolver"]), out: join(tmp, "site") });
for (const page of ["index.html", "apps/index.html"]) assert.match(readFileSync(join(tmp, "site", page), "utf8"), /href="\/apps\/eas\/"/, `${page} links the EAS app`);
ok("the home page and /apps/ link /apps/eas/");
const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
const open = (path, o = {}) => openPage(browser, site.base, chain, path, { account: ACCOUNT, errors, ...o });
const shot = async (pg, name) => { if (shots) await snap(pg, shots, name); };
const idle = (pg) => pg.waitForFunction(() => document.querySelector("#app-main")?.getAttribute("aria-busy") === "false", null, { timeout: 20000 });
const go = async (pg, hash) => { await pg.evaluate((x) => { location.hash = x; }, hash); await pg.waitForTimeout(50); await idle(pg); };
async function oneTx(pg, btn) {
  const k = chain.sent.length;
  const oks = await pg.locator(".txlist .pill.ok").count();
  await pg.locator(btn).first().click();
  await pg.waitForFunction((n) => document.querySelectorAll(".txlist .pill.ok").length > n, oks, { timeout: 20000 });
  assert.equal(chain.sent.length, k + 1, "exactly one wallet transaction");
  return evmCallsOf(chain, chain.sent.at(-1)).map((c) => {
    const to = getAddress(toBeHex(c.to, 20));
    return { to, tx: (to === SREG ? RI : EI).parseTransaction({ data: c.data }) };
  });
}
const why = (pg) => pg.locator(".eas-form .why-off").first().innerText();

// ---------------------------------------------------------------- home, lists, schema page

let p = await open("/apps/eas/");
await p.waitForSelector(".eas-home");
await idle(p);
const stats = await p.locator(".eas-stats").innerText();
for (const re of [/Total attestations\s*4/, /Total schemas\s*3/, /Unique attesters\s*1/, /Timestamped\s*1/]) assert.match(stats, re);
const home = await p.locator(".eas-home").innerText();
assert.match(home, /Rating \(#2\)/);
assert.match(home, /Revoked/);
assert.match(home, /uint256\s+score/);
ok("home: counts (4 attestations, 3 schemas, 1 attester, 1 timestamp), recent attestations with schema names from the naming schema and the revoked one, recent schemas with their fields");
await shot(p, "eas-home-desktop");
await desktopLayout(p, "eas home");
await compactLayouts(p, "eas home");

await go(p, `#/schema/${lc(S2)}`);
let txt = await p.locator(".eas-view").innerText();
for (const re of [/Rating \(#2\)/, new RegExp(S2), /Revocable\s*yes/, /score/, /uint256/, /comment/, /Attestations\s*2/]) assert.match(txt, re);
assert.equal(await p.locator(".eas-view .apanel:has(h2:text-is('Attestations under this schema')) tbody tr").count(), 2);
ok("schema page: name, UID, revocable, fields, the 2 attestations under it");
await go(p, "#/schemas");
assert.equal(await p.locator(".eas-view tbody tr").count(), 3);
await go(p, "#/attestations");
assert.equal(await p.locator(".eas-view tbody tr").count(), 4);
ok("lists: 3 schemas, 4 attestations");
await p.close();

// ---------------------------------------------------------------- attestation page (deep link survives a reload)

p = await open(`/apps/eas/#/attestation/${lc(A1)}`);
await p.waitForSelector(".eas-view h2:has-text('Attestation')");
await p.reload();
await p.waitForSelector(".eas-view h2:has-text('Attestation')");
txt = await p.locator(".eas-view").innerText();
for (const re of [/Valid/, /great work/, /score/, /\b9\b/, /Rating \(#2\)/, /Expiration\s*never/, /Revoked\s*no/]) assert.match(txt, re);
await connect(p);
await p.waitForSelector(".eas-view .why-off");
assert.match(await p.locator(".eas-view .why-off").innerText(), /Only the attester \(0x0000…/);
ok("attestation page: decoded fields (score 9, comment), status, schema name; reload keeps the deep link; Revoke is off for someone else's attestation and says only the attester can");
await go(p, `#/attestation/${lc(A4)}`);
assert.equal(await p.locator("button:text-is('Revoke')").count(), 0);
assert.match(await p.locator(".eas-view").innerText(), /Revocable\s*no/);
ok("attestation page: a non-revocable attestation has no Revoke");
await p.close();

// ---------------------------------------------------------------- register a schema

p = await open("/apps/eas/#/schemas/new");
await connect(p);
await p.waitForSelector(".eas-form");
await p.locator(".eas-row input").first().fill("subject");
await p.locator(".eas-row select").first().selectOption("address");
await p.click("button:text-is('Add field')");
await p.locator(".eas-row input").nth(1).fill("rating");
await p.locator(".eas-row select").nth(1).selectOption("uint8");
const NEW = "address subject,uint8 rating", SN = L.schemaUid(NEW, ZeroAddress, true);
await p.waitForSelector(`.eas-prev:has-text('${NEW}')`);
assert.match(await p.locator(".eas-prev").innerText(), new RegExp(SN));
await shot(p, "eas-register-desktop");
await desktopLayout(p, "eas register");
await compactLayouts(p, "eas register");
let d = await oneTx(p, ".eas-form .eas-btn");
assert.deepEqual(d.map((c) => [c.to, c.tx.name, ...c.tx.args]), [[SREG, "register", NEW, ZeroAddress, true]]);
await p.waitForFunction((u) => location.hash === `#/schema/${u}`, lc(SN));
await p.waitForSelector(".eas-view h2:has-text('Schema #4')");
ok(`register: the field builder makes "${NEW}", previews its UID, sends SchemaRegistry.register(schema, no resolver, true) and opens the new schema #4`);

// The same schema again is refused before anything is sent.
await go(p, "#/schemas/new");
await p.locator(".eas-row input").first().fill("score");
await p.locator(".eas-row select").first().selectOption("uint256");
await p.click("button:text-is('Add field')");
await p.locator(".eas-row input").nth(1).fill("comment");
await p.waitForSelector(".eas-form .why-off:has-text('already registered')");
await p.locator(".eas-row input").nth(1).fill("2x");
await p.waitForSelector(".eas-form .why-off:has-text('is not a field name')");
ok("register: an existing schema and a bad field name are refused in the page, with the reason");

// Name it under the naming schema.
await go(p, `#/schema/${lc(SN)}`);
await p.locator(".apanel:has(h2:text-is('Name this schema')) input").fill("Peer review");
d = await oneTx(p, ".apanel:has(h2:text-is('Name this schema')) .eas-btn");
assert.equal(d[0].tx.args[0][0], L.NAME_SCHEMA_UID);
await p.waitForSelector(".eas-view h2:has-text('Peer review (#4)')");
ok("name a schema: an attestation under the naming schema (bytes32 schemaId, string name); the page then calls it Peer review (#4)");

// ---------------------------------------------------------------- attest

await p.click(`a[href='#/attest/${lc(SN)}']`);
await p.waitForSelector(".eas-form input");
assert.match(await p.locator(".eas-note").innerText(), /need an EIP-712 signature from an Ethereum key/);
const fld = (label) => p.locator(`.eas-form .fld:has(.pn:text-is('${label}')) input`);
await fld("subject").fill(ALICE);
await fld("rating").fill("300");
await p.waitForSelector(".eas-form .why-off:has-text('rating is outside 0 to 2^8 - 1')");
await fld("rating").fill("5");
await fld("Recipient").fill("alice.eth");
await p.waitForSelector(".eas-form .note:has-text('alice.eth resolves to')");
await fld("Referenced attestation").fill("0x" + "ee".repeat(32));
await p.waitForSelector(".eas-form .why-off:has-text('referenced attestation does not exist')");
await fld("Referenced attestation").fill(lc(A1));
await p.locator(".eas-form select").last().selectOption("604800");
await p.waitForSelector(".eas-form .eas-btn:not([disabled])");
await shot(p, "eas-attest-desktop");
await desktopLayout(p, "eas attest");
await compactLayouts(p, "eas attest");
d = await oneTx(p, ".eas-form .eas-btn");
const [schema, ad] = d[0].tx.args[0];
assert.equal(schema, SN);
assert.deepEqual([ad[0], ad[1], ad[2], ad[3], ad[5]], [ALICE, W.now + 7n * DAY, true, lc(A1), 0n]);
assert.deepEqual(L.decodeData(L.parseSchema(NEW), ad[4]).map((x) => x.value), [ALICE, 5n]);
const MINE = [...W.atts.keys()].at(-1);
await p.waitForFunction((u) => location.hash === `#/attestation/${u}`, lc(MINE));
await p.waitForSelector(".eas-view h2:has-text('Attestation')");
txt = await p.locator(".eas-view").innerText();
assert.match(txt, /Peer review \(#4\)/);
assert.match(txt, /\b5\b/);
ok("attest: form from the schema (address, uint8; 300 refused), recipient alice.eth through ENS, refUID checked, 7-day expiry: EAS.attest with the encoded data; the UID from the Attested log opens the new attestation");
await shot(p, "eas-attestation-desktop");
await desktopLayout(p, "eas attestation");
await compactLayouts(p, "eas attestation");

// Revoke it (confirm first).
await p.click("button:text-is('Revoke')");
await p.waitForSelector("dialog.hdconfirm[open]");
const k = chain.sent.length, before = await p.locator(".txlist .pill.ok").count();
await p.click("dialog.hdconfirm button:text-is('Revoke')");
await p.waitForFunction((x) => document.querySelectorAll(".txlist .pill.ok").length > x, before, { timeout: 20000 });
assert.equal(chain.sent.length, k + 1);
const rv = EI.parseTransaction({ data: evmCallsOf(chain, chain.sent.at(-1))[0].data });
assert.deepEqual([rv.name, rv.args[0][0], rv.args[0][1][0]], ["revoke", SN, MINE]);
await p.waitForSelector(".eas-view h2 .pill:text-is('Revoked')");
ok("revoke: after the confirm dialog, EAS.revoke((schema, (uid, 0))); the page shows Revoked");

// A non-revocable schema: Revocable is off and fixed.
await go(p, `#/attest/${lc(S3)}`);
assert.equal(await p.locator(".eas-form .fld:has(.eas-check:has-text('Revocable')) input").isDisabled(), true);
assert.equal(await p.locator(".eas-form .fld:has(.eas-check:has-text('Revocable')) input").isChecked(), false);
ok("attest: under a non-revocable schema the Revocable box is off and cannot be turned on");

// ---------------------------------------------------------------- address and timestamp

await p.click(".eas-nav a:text-is('Your attestations')");
await p.waitForSelector(".eas-view h2:text-is('Your attestations')");
txt = await p.locator(".eas-view .tiles").innerText();
for (const re of [/Attestations made\s*2/, /Attestations received\s*2/, /Schemas registered\s*1/]) assert.match(txt, re);
ok("your attestations: 2 made (the name and the peer review), 2 received, 1 schema registered");

await go(p, "#/timestamp");
await p.locator("#eas-ts").fill("release v1");
await p.waitForSelector(".eas-form .why-off:has-text('Already timestamped')");
await p.locator("#eas-ts").fill("release v2");
const key = keccak256(toUtf8Bytes("release v2"));
await p.waitForSelector(`.eas-prev:has-text('${key}')`);
d = await oneTx(p, ".eas-form .eas-btn");
assert.deepEqual([d[0].tx.name, d[0].tx.args[0]], ["timestamp", key]);
await p.waitForSelector(".apanel:has(h2:text-is('Recent timestamps')) tbody tr >> nth=1");
ok("timestamp: text is hashed with keccak256; a value already timestamped is refused with its time; EAS.timestamp(hash) adds it to Recent timestamps");
await shot(p, "eas-timestamp-desktop");
await p.close();

// ---------------------------------------------------------------- accessibility

for (const theme of ["light", "dark"]) {
  for (const width of [1440, 390]) {
    for (const hash of ["#/", `#/schema/${lc(S2)}`, "#/schemas/new", `#/attest/${lc(SN)}`, `#/attestation/${lc(A1)}`, `#/address/${ME}`, "#/timestamp"]) {
      const q = await open(`/apps/eas/${hash}`, { width, theme });
      await connect(q);
      await q.waitForSelector(".eas-view > *:not(.skel-table)");
      await idle(q);
      await q.waitForTimeout(200);
      await axeCheck(q, `${theme} ${width} ${hash}`);
      if (shots && theme === "light" && width === 390 && ["#/", "#/schemas/new"].includes(hash) || (shots && theme === "light" && width === 390 && hash.startsWith("#/attest"))) {
        await shot(q, `eas-${hash.replace(/[#/]/g, "").split("0x")[0] || "home"}-mobile`);
      }
      await q.close();
    }
  }
}
ok("axe-core: home, schema, register, attest, attestation, address and timestamp: no WCAG A/AA violations in light and dark at 1440 and 390 px");
site.close();

// ---------------------------------------------------------------- without ENS or the registry's address

const site2 = await serveSite({ data: dataDir, state: stateDir("state2", ["eas"]), out: join(tmp, "site2") });
p = await openPage(browser, site2.base, chain, `/apps/eas/#/attest/${lc(S2)}`, { account: ACCOUNT, errors });
await connect(p);
await p.waitForSelector(".eas-form input");
await p.locator(".eas-form .fld:has(.pn:text-is('score')) input").fill("1");
await p.locator(".eas-form .fld:has(.pn:text-is('Recipient')) input").fill("alice.eth");
await p.waitForSelector(".eas-form .why-off:has-text('ENS is not deployed on this network: enter an address')");
ok("without ENS: a .eth recipient says ENS is not deployed here; SchemaRegistry comes from EAS.getSchemaRegistry() when the site data has no address for it");
await p.close();
site2.close();

// ---------------------------------------------------------------- not deployed

const out3 = join(tmp, "site3");
const site3 = await serveSite({ data: dataDir, state: stateDir("state3", []), out: out3 });
assert.equal(existsSync(join(out3, "apps", "eas", "index.html")), false);
assert.doesNotMatch(readFileSync(join(out3, "apps", "index.html"), "utf8"), /\/apps\/eas\//);
ok("not deployed: without EAS there is no /apps/eas/ page and /apps/ has no EAS card");
site3.close();

await browser.close();
rmSync(tmp, { recursive: true, force: true });
if (errors.length) {
  console.error(errors.join("\n"));
  process.exit(1);
}
console.log(`${n} checks passed`);
