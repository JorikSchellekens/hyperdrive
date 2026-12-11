// The first-time-user pieces: the glossary that backs the "?" popovers and
// /glossary/, and the error messages that say what to do next.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";

// A minimal DOM for h() (ui.js): enough for friendlyError's fix links.
class El {
  constructor(tag) { this.tag = tag; this.attrs = {}; this.kids = []; this.listeners = {}; }
  setAttribute(k, v) { this.attrs[k] = String(v); }
  getAttribute(k) { return this.attrs[k]; }
  addEventListener(k, f) { this.listeners[k] = f; }
  append(...k) { this.kids.push(...k); }
  set className(v) { this.attrs.class = v; }
  get textContent() { return this.kids.map((k) => (typeof k === "string" ? k : k.textContent)).join(""); }
  set textContent(v) { this.kids = [String(v)]; }
}
globalThis.Node = El;
globalThis.document = { createElement: (t) => new El(t), createTextNode: (t) => t, addEventListener() {} };

const { friendlyError, STRK_FAUCET } = await import("../src/apps/common.js");
const { TERMS, labelHelp } = await import("../src/apps/ds.js");
const G = JSON.parse(readFileSync(new URL("../../glossary.json", import.meta.url)));

test("glossary: every term has a group, a name and a one-paragraph definition; UI labels map to one term each", () => {
  const seen = new Map();
  for (const [k, t] of Object.entries(G.terms)) {
    assert.match(k, /^[a-z0-9-]+$/, `anchor ${k}`);
    for (const f of ["group", "term", "short"]) assert.ok(t[f], `${k}: ${f}`);
    assert.ok(t.short.length <= 320, `${k}: the popover text is short`);
    assert.doesNotMatch(`${t.short} ${t.long || ""}`, /—/, `${k}: no em dash`);
    for (const l of t.labels || []) {
      assert.ok(!seen.has(l.toLowerCase()), `label "${l}" maps to ${seen.get(l.toLowerCase())} and ${k}`);
      seen.set(l.toLowerCase(), k);
    }
  }
  assert.equal(Object.keys(TERMS).length, Object.keys(G.terms).length);
});

test("glossary: the terms the brief names are all defined", () => {
  for (const k of ["testnet", "strk", "tusd", "lltv", "health-factor", "utilization", "tick-range", "fee-tier", "slippage", "price-impact", "vstrk",
    "delegate", "quorum", "timelock", "commit-reveal", "resolver", "primary-name", "offer", "listing", "conduit", "native-payout"]) assert.ok(G.terms[k], k);
});

test("every help(\"key\") and term(\"key\") in the app code names a glossary term", () => {
  const dir = new URL("../src/apps/", import.meta.url);
  for (const f of readdirSync(dir).filter((x) => x.endsWith(".js"))) {
    const src = readFileSync(new URL(f, dir), "utf8");
    for (const m of src.matchAll(/\b(?:help|term)\("([a-z0-9-]+)"/g)) assert.ok(G.terms[m[1]], `${f}: help("${m[1]}") is not in glossary.json`);
  }
});

test("labelHelp: tile and table labels get their term's help, case-insensitively; others none", () => {
  assert.equal(labelHelp("Health factor").attrs["data-term"], "health-factor");
  assert.equal(labelHelp("lltv").attrs["data-term"], "lltv");
  assert.equal(labelHelp("Quorum").getAttribute("aria-label"), "What is Quorum?");
  assert.equal(labelHelp("Total supply"), null);
});

test("friendlyError: each known failure says what happened and offers the fix", () => {
  const rejected = friendlyError({ code: "ACTION_REJECTED" });
  assert.match(rejected.text, /declined it in the wallet/);
  assert.equal(rejected.fix, null);

  const fee = friendlyError(new Error("Account validation failed: Resources bounds (l2_gas) exceed balance (0)"), null, { need: "0.5" });
  assert.match(fee.text, /not have enough STRK/);
  assert.equal(fee.fix.attrs.href, STRK_FAUCET);
  assert.match(fee.fix.textContent, /Get 0.5 Sepolia STRK/);

  const undeployed = friendlyError(new Error("Contract not found"));
  assert.match(undeployed.text, /not deployed yet/);
  assert.equal(undeployed.fix.attrs.href, STRK_FAUCET);

  assert.match(friendlyError({ code: 4901, message: "the wallet is on another Starknet network (chainId mismatch)" }).text, /Switch it to Starknet Sepolia/);

  let retried = false;
  const rpc = friendlyError(new TypeError("Failed to fetch"), null, { retry: () => { retried = true; } });
  assert.match(rpc.text, /RPC did not answer/);
  rpc.fix.listeners.click();
  assert.ok(retried);

  assert.equal(friendlyError(new Error("reverted: InsufficientLiquidity()")).text, "reverted: InsufficientLiquidity()");
});

test("friendlyError: a stale Pragma price says the feed is stale and how old it is", async () => {
  const { AbiCoder, id } = await import("ethers");
  const updated = Math.floor(Date.now() / 1000) - 19 * 3600;
  const data = id("StalePrice(uint128,uint64)").slice(0, 10) +
    AbiCoder.defaultAbiCoder().encode(["uint128", "uint64"], [0x5354524b2f555344n, updated]).slice(2);
  const r = friendlyError({ data, message: "execution reverted" });
  assert.match(r.text, /price feed is stale/);
  assert.match(r.text, /STRK\/USD price was last updated 19\.0 hours ago/);
  assert.equal(r.fix, null);
});
