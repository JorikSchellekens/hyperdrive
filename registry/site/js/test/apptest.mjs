// Shared pieces of the Vault V2 and EAS browser suites (vault2-e2e.mjs,
// eas-e2e.mjs): build and serve the site, open pages on the mock chain with
// the test signer, and run the transactions a page sends against contract
// models written in JS.
//
//   const site = await serveSite({ data, state, tmp })       // build.py + a static server
//   const w = txModels(chain, { apply, snapshot, restore })  // wallet transactions -> apply()
//   const pg = await openPage(browser, site.base, chain, path, { width, account, errors })
//
// txModels: each EVM call of a wallet transaction (`__evm_call`) goes to
// apply(sender, toAlias, data, emit) in order. apply throws { revert: hex }
// (or an Error) to revert: the models' state is restored from snapshot()
// and the receipt says REVERTED with the revert data, as Starknet would.
// starknet_estimateFee (the shim's check before the wallet opens) runs the
// same calls on a copy and throws the revert, so a failing call is "Not
// sent" with its decoded reason. Receipts carry the events the calls emitted.

import { execFileSync } from "node:child_process";
import { readFileSync, existsSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import * as F from "../src/felt.js";

const SITE = new URL("../../", import.meta.url).pathname;
const TYPES = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".json": "application/json", ".png": "image/png", ".webp": "image/webp", ".svg": "image/svg+xml" };

/// Build the site from `data` with registry state `state` into `out`, and serve it.
export async function serveSite({ data, state, out }) {
  execFileSync("python3", [join(SITE, "build.py"), "--data", data, "--out", out, "--state", state], { stdio: ["ignore", "ignore", "inherit"] });
  const srv = createServer((req, res) => {
    let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
    if (p.endsWith("/")) p += "index.html";
    const f = join(out, p);
    if (!f.startsWith(out) || !existsSync(f)) { res.writeHead(404); res.end(); return; }
    res.writeHead(200, { "content-type": TYPES[extname(f)] || "application/octet-stream" });
    res.end(readFileSync(f));
  });
  await new Promise((r) => srv.listen(0, "127.0.0.1", r));
  return { base: `http://127.0.0.1:${srv.address().port}`, close: () => srv.close() };
}

/// The EVM calls of Starknet calls: [{ to: alias (bigint), data: hex, entry }].
export function evmCallsOf(chain, calls) {
  return calls.map((c) => {
    const sn = BigInt(c.contract_address);
    const to = (chain.bySn.get(sn) || {}).alias;
    if (c.entry_point !== "__evm_call") return { to, entry: c.entry_point, data: null, calldata: (c.calldata || []).map(BigInt) };
    const felts = c.calldata.map(BigInt);
    return { to, entry: c.entry_point, data: "0x" + Buffer.from(F.decodeBytes(felts.slice(1, 1 + Number(felts[0])))).toString("hex") };
  });
}

/// The calls of an invoke's account calldata ([n, (to, selector, len, data...)...]).
function invokeCalls(chain, inv) {
  const cd = inv.calldata.map(BigInt);
  const out = [];
  let i = 1;
  for (let k = 0; k < Number(cd[0]); k++) {
    const to = cd[i], sel = cd[i + 1], len = Number(cd[i + 2]);
    const data = cd.slice(i + 3, i + 3 + len);
    i += 3 + len;
    const alias = (chain.bySn.get(to) || {}).alias;
    if (sel !== BigInt(F.snSelector("__evm_call"))) { out.push({ to: alias, entry: sel, data: null }); continue; }
    out.push({ to: alias, entry: "__evm_call", data: "0x" + Buffer.from(F.decodeBytes(data.slice(1, 1 + Number(data[0])))).toString("hex") });
  }
  return out;
}

const revertHex = (e) => (e && typeof e.revert === "string" ? e.revert : "0x08c379a0" + Buffer.from(String((e && e.message) || e)).toString("hex").padEnd(64, "0"));

/// Wallet transactions on JS contract models (see the header).
export function txModels(chain, { apply, snapshot, restore, sender }) {
  const reverted = new Map(); // tx hash -> revert hex
  const run = (calls, emit) => {
    for (const c of calls) {
      if (c.data === null) continue; // native token calls (STRK approve): not modelled
      apply(sender, c.to, c.data, emit);
    }
  };
  chain.onExecute = (calls) => {
    const hash = "0x" + (0xabc000 + chain.sent.length).toString(16);
    const snap = snapshot();
    const n = chain.events.length;
    const emit = (sn, topics, data) => {
      chain.log(sn, topics, data, chain.head);
      chain.events.at(-1).transaction_hash = hash;
    };
    try {
      run(evmCallsOf(chain, calls), emit);
    } catch (e) {
      restore(snap);
      chain.events.length = n;
      reverted.set(BigInt(hash), revertHex(e));
    }
  };
  chain.onEstimate = (inv) => {
    const snap = snapshot();
    const n = chain.events.length;
    try {
      run(invokeCalls(chain, inv), () => {});
    } catch (e) {
      throw chain.revert(revertHex(e));
    } finally {
      restore(snap);
      chain.events.length = n;
    }
  };
  const answer = chain.answer.bind(chain);
  chain.answer = (m, p) => {
    const r = answer(m, p);
    if (m !== "starknet_getTransactionReceipt") return r;
    const h = BigInt(p[0]);
    const events = chain.events.filter((e) => BigInt(e.transaction_hash) === h).map(({ from_address, keys, data }) => ({ from_address, keys, data }));
    if (reverted.has(h)) {
      const felts = F.encodeBytes(Buffer.from(reverted.get(h).slice(2), "hex")).map(F.hex).join(", ");
      return { ...r, events: [], execution_status: "REVERTED", revert_reason: `Error in the called contract: 0x68645f726576657274 ('hd_revert'), ${felts})` };
    }
    return { ...r, events };
  };
  return { reverted };
}

/// A page on the mock chain with the test signer (window.__hdDevSigner).
export async function openPage(browser, base, chain, path, { width = 1440, account, errors, theme } = {}) {
  const ctx = await browser.newContext({ viewport: { width, height: width < 600 ? 844 : 900 }, colorScheme: theme || "light" });
  if (theme) await ctx.addInitScript((t) => { try { localStorage.setItem("theme", t); } catch (e) { /* */ } }, theme);
  const pg = await ctx.newPage();
  pg.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  pg.on("console", (m) => { if (m.type() === "error" && !/Failed to load resource/.test(m.text())) errors.push(`${path}: ${m.text()}`); if (process.env.HD_DEBUG) console.error("console", m.text()); });
  await pg.route("http://mock.rpc/**", async (route) => {
    const body = JSON.parse(route.request().postData());
    const res = Array.isArray(body) ? body.map((r) => chain.handle(r)) : chain.handle(body);
    await route.fulfill({ status: 200, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: JSON.stringify(res) });
  });
  await pg.exposeFunction("__mockExecute", (calls) => chain.execute(calls));
  await pg.addInitScript((a) => {
    window.__hdDevSigner = { signer: async () => ({ kind: "dev", name: "Test signer", address: a, chainId: "0x534e5f5345504f4c4941", execute: (calls) => window.__mockExecute(calls) }) };
  }, account);
  await pg.goto(base + path);
  const close = pg.close.bind(pg);
  pg.close = async () => { await close(); await ctx.close(); };
  return pg;
}

/// Connect the test signer from the header's wallet menu.
export async function connect(pg) {
  await pg.click("#app-wallet button:has-text('Connect wallet')");
  await pg.click("#app-wallet .wbtn.dev");
  await pg.waitForSelector("#app-wallet .dot.ok");
}

/// Copy a site data dir to `dir` with the network's RPC pointed at the mock
/// (and `registry` as HdRegistry), dropping the Starknet addresses of `slugs`
/// so registry state provides them. `catalog`: [slug, name, protocol] entries
/// added to the catalog when the data has none (sample-data predates them),
/// shaped like the morpho-blue entry. Returns the network key.
export function mockData(src, dir, { registry, slugs = [], catalog = [] }, fs) {
  const { mkdirSync, readdirSync, copyFileSync, writeFileSync } = fs;
  const index = JSON.parse(readFileSync(join(src, "index.json")));
  mkdirSync(join(dir, "contracts"), { recursive: true });
  const net = index.network;
  index.networks = { ...(index.networks || {}), [net]: { ...((index.networks || {})[net] || {}), rpc: ["http://mock.rpc/rpc"], registry, dev: true } };
  for (const f of readdirSync(join(src, "contracts"))) copyFileSync(join(src, "contracts", f), join(dir, "contracts", f));
  for (const slug of slugs) {
    const p = join(dir, "contracts", slug + ".json");
    if (existsSync(p)) {
      const d = JSON.parse(readFileSync(p));
      d.starknet = { ...(d.starknet || {}), address: null, alias: null };
      writeFileSync(p, JSON.stringify(d));
    }
  }
  const tmpl = index.contracts.find((c) => c.slug === "morpho-blue");
  for (const [slug, name, protocol] of catalog) {
    if (index.contracts.some((c) => c.slug === slug)) continue;
    index.contracts.push({ ...tmpl, slug, name, protocol, kind: "infra", ethereum: { address: null }, starknet: { address: null }, tiers: null, fits: false });
    const d = JSON.parse(readFileSync(join(dir, "contracts", "morpho-blue.json")));
    writeFileSync(join(dir, "contracts", slug + ".json"), JSON.stringify({ ...d, slug, name, protocol, kind: "infra", abi: null, starknet: { network: net, address: null, alias: null },
      description: `${name} (test catalog entry).`, attestations: [], gas: [], tests: { diff_runs: [], summary: null } }));
  }
  writeFileSync(join(dir, "index.json"), JSON.stringify(index));
  return net;
}
