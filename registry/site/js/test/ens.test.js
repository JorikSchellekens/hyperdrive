// The ENS app's helpers: name parsing, hashes against known ENS values, DNS
// wire names, fuses, registration phases, prices and the pending store.
import { test } from "node:test";
import assert from "node:assert/strict";
import * as E from "../src/apps/ens-lib.js";

test("parseName: bare labels get .eth, names are ENSIP-15 normalized", () => {
  assert.deepEqual(E.parseName("Vitalik"), { name: "vitalik.eth", label: "vitalik", eth2ld: true, labels: ["vitalik", "eth"] });
  assert.equal(E.parseName("  nick.ETH ").name, "nick.eth");
  const sub = E.parseName("pay.nick.eth");
  assert.equal(sub.eth2ld, false);
  assert.equal(sub.label, null);
  assert.ok(E.parseName("").error);
  assert.ok(E.parseName("a b").error);
  assert.ok(E.parseName("foo..eth").error);
  assert.equal(E.strlen("abc"), 3);
  assert.equal(E.strlen("\u{1F600}\u{1F600}\u{1F600}"), 3);
});

test("hashes: the namehash of eth and addr.reverse as in the ENS deployment scripts", () => {
  // catalog.toml: base registrar arg namehash("eth"), setup keccak("eth") and namehash("addr.reverse").
  assert.equal(E.namehash("eth"), "0x93cdeb708b7545dc668eb9280176169d1c33cfd8ed6f04690a0bcc88a93fc4ae");
  assert.equal(E.labelhash("eth"), "0x4f5b812789fc606be1b3b16908db13fc7a9adf7ca72641f84d75b47069d3d7f0");
  assert.equal(E.namehash("addr.reverse"), "0x91d1777781884d03a6757a803996e38de2a42967fb37eeaca72729271025a9e2");
  const a = "0x00000000000000000000000000000000000000AB";
  assert.equal(E.reverseNode(a), E.namehash("00000000000000000000000000000000000000ab.addr.reverse"));
});

test("DNS wire names round-trip; malformed ones are null", () => {
  const w = E.dnsEncode("foo.eth");
  assert.equal(w, "0x03666f6f0365746800");
  assert.equal(E.dnsDecode(w), "foo.eth");
  assert.equal(E.dnsDecode("0x03666f"), null);
  assert.equal(E.dnsDecode("0x0366"), null);
  assert.equal(E.dnsDecode("0x00"), "");
});

test("fuses: a .eth 2LD registered by the controller has PARENT_CANNOT_CONTROL and IS_DOT_ETH burned", () => {
  const f = E.fuseList((1 << 16) | (1 << 17));
  assert.deepEqual(f.filter((x) => x.burned).map((x) => x.name), ["PARENT_CANNOT_CONTROL", "IS_DOT_ETH"]);
  assert.equal(f.length, 10);
});

test("nameStatus and phase follow the expiry, grace period and commitment ages", () => {
  const G = 90n * 86400n;
  assert.equal(E.nameStatus(0n, G, 100n), "available");
  assert.equal(E.nameStatus(200n, G, 100n), "registered");
  assert.equal(E.nameStatus(200n, G, 200n), "grace");
  assert.equal(E.nameStatus(200n, G, 200n + G), "available");
  assert.equal(E.phase(0n, 1000n, 60n, 86400n), "commit");
  assert.equal(E.phase(1000n, 1059n, 60n, 86400n), "wait");
  assert.equal(E.phase(1000n, 1060n, 60n, 86400n), "ready");
  assert.equal(E.phase(1000n, 1000n + 86400n, 60n, 86400n), "ready");
  assert.equal(E.phase(1000n, 1001n + 86400n, 60n, 86400n), "expired");
});

test("prices: margin rounds up, USD at an 8-decimal answer", () => {
  assert.equal(E.withMargin(10000n), 10300n);
  assert.equal(E.withMargin(1n), 2n);
  assert.equal(E.withMargin(0n), 0n);
  // 10 STRK at $0.15 (15000000 with 8 decimals) is $1.50.
  assert.equal(E.usdOf(10n * 10n ** 18n, 15000000n), 15n * 10n ** 17n);
  assert.equal(E.dateText(0), "1 Jan 1970, 00:00 UTC");
  // The catalog's 5-character rent for a year is 4.999999992 USD: shown as $5.00.
  assert.equal(E.usdText(158548959918n * E.YEAR), "$5.00");
  assert.equal(E.usdText(1234567n * 10n ** 15n), "$1,234.57");
  assert.equal(E.round18(39999999937000000000n, 4), 40n * 10n ** 18n);
  assert.equal(E.YEAR, 365n * 86400n);
});

test("PendingStore keeps a registration across reloads and drops it", () => {
  const mem = new Map();
  const storage = { getItem: (k) => mem.get(k) ?? null, setItem: (k, v) => mem.set(k, v), removeItem: (k) => mem.delete(k) };
  const s = new E.PendingStore(storage, "k");
  assert.equal(s.get("foo"), null);
  s.put("foo", { owner: "0x01", duration: E.YEAR, secret: "0x22", resolver: "0x00", data: ["0x33"], reverseRecord: true, fuses: 0, commitment: "0x44" });
  const again = new E.PendingStore(storage, "k").get("foo");
  assert.equal(again.duration, E.YEAR);
  assert.deepEqual(again.data, ["0x33"]);
  s.drop("foo");
  assert.equal(mem.has("k"), false);
  storage.setItem("k", "not json");
  assert.deepEqual(s.all(), {});
  const sec = E.randomSecret();
  assert.match(sec, /^0x[0-9a-f]{64}$/);
});

test("affordability: the shortfall against the amount sent, null without a wallet", () => {
  assert.deepEqual(E.affordability(100n, 150n), { ok: true, short: 0n });
  assert.deepEqual(E.affordability(100n, 40n), { ok: false, short: 60n });
  assert.deepEqual(E.affordability(100n, null), { ok: null, short: 0n });
});

test("clockText: m:ss, h:mm:ss from an hour", () => {
  assert.equal(E.clockText(60n), "1:00");
  assert.equal(E.clockText(9), "0:09");
  assert.equal(E.clockText(3725), "1:02:05");
  assert.equal(E.clockText(-3), "0:00");
});

test("avatarSvg: the same name gives the same avatar, other names other hues", () => {
  assert.equal(E.avatarSvg("alice.eth"), E.avatarSvg("alice.eth"));
  assert.notEqual(E.avatarSvg("alice.eth"), E.avatarSvg("bob.eth"));
  assert.match(E.avatarSvg("alice.eth", 64), /^<svg[^>]+width="64"/);
});
