// End to end against a local starknet-devnet, in headless Chrome
// (playwright-core with the installed Chrome; no browser download).
//
//   starknet-devnet --seed 0 --port 5077 &
//   HD_NETWORKS_FILE=/tmp/nets.toml hyperdrive deploy examples/Token.sol --args '"Hyper Token", "HYP", 1000000000000000000000000' \
//       --network http://127.0.0.1:5077/rpc --account devnet          (and examples/Counter.sol --args 5)
//   uv run registry/site/tools/devnet_data.py --rpc http://127.0.0.1:5077/rpc --out /tmp/d examples/Token.sol examples/Counter.sol
//   uv run registry/site/build.py --data /tmp/d --out /tmp/s --dev-signer && python3 -m http.server -d /tmp/s 8078 &
//   node test/e2e.mjs http://127.0.0.1:8078 http://127.0.0.1:5077/rpc <screenshot dir>
//
// Exercises read (scalars, strings, arrays, tuples, signed ints, a panic),
// write through the devnet signer (a transfer, a preflight revert with a
// custom error, Counter increment and an overflow Panic), events and search.

import { chromium } from "playwright-core";
import assert from "node:assert/strict";

const [base, rpcUrl, shots] = process.argv.slice(2);
const rpc = async (method, params) => (await (await fetch(rpcUrl, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })).json()).result;
const accts = await rpc("devnet_getPredeployedAccounts", {});
const a0 = accts[0].address;
const a1 = accts[1].address;
const low160 = (a) => "0x" + (BigInt(a) & ((1n << 160n) - 1n)).toString(16).padStart(40, "0");

const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

async function open(path, opts = {}) {
  const page = await browser.newPage({ viewport: { width: opts.width || 1280, height: 900 }, colorScheme: opts.theme || "light" });
  page.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  page.on("console", (m) => { if (m.type() === "error") errors.push(`${path}: ${m.text()}`); });
  await page.goto(base + path);
  return page;
}

async function fn(page, tab, name) {
  const card = page.locator(`#x-${tab} details.fn`).filter({ has: page.locator(`.fname:text-is("${name}")`) }).first();
  if (!(await card.evaluate((d) => d.open))) await card.locator("summary").click();
  return card;
}

async function query(card, values, button = "Query") {
  const inputs = card.locator(".fform input[type=text]");
  for (let i = 0; i < values.length; i++) await inputs.nth(i).fill(values[i]);
  await card.locator(`.fform button[type=submit]`).click();
}

// ---------------------------------------------------------------- Token: overview
let p = await open("/contracts/devnet-token/");
await p.waitForSelector(".vok:has-text('Matches the registry build')");
ok("overview: class hash on chain matches the registry");
await p.waitForSelector(".vok:has-text('resolves back')");
ok("overview: alias resolves back in HdRegistry");
await p.waitForSelector(".tile:has-text('Hyper Token')");
const supply = await p.locator(".tile", { hasText: "totalSupply" }).innerText();
assert.match(supply, /1,000,000,000,000,000,000,000,000/);
assert.match(supply, /= 1,000,000 HYP/);
ok("overview: token state (name, totalSupply with decimals)");

// ---------------------------------------------------------------- read
await p.click("#t-read");
await p.waitForSelector("#x-read details.fn");
await p.waitForFunction(() => [...document.querySelectorAll("#x-read .inl")].some((e) => e.textContent.includes("HYP")));
ok("read: zero-argument views shown inline");
let c = await fn(p, "read", "balanceOf");
await query(c, [a0]);
await c.locator(".res").waitFor();
const bal = (await c.locator(".res dd").innerText()).split(" ")[0];
assert.match(bal, /^\d{1,3}(,\d{3})+$/);
ok("read: balanceOf(Starknet address) maps to the alias and returns the balance");
await query(c, [low160(a0)]);
await c.locator(`.res:has-text('${bal}')`).waitFor();
ok("read: balanceOf(EVM address) gives the same balance");
c = await fn(p, "read", "describe");
await query(c, [a0]);
await c.locator(".res .str").waitFor({ timeout: 8000 }).catch(async (e) => { console.log(await c.innerText()); throw e; });
assert.equal(await c.locator(".res .str").innerText(), `"Hyper Token:HYP balance ${bal.replace(/,/g, "")}"`);
ok("read: string result");
c = await fn(p, "read", "signedMath");
await query(c, ["-7", "2"]);
await c.locator(".res dl.outs").waitFor();
const sm = await c.locator(".res dl.outs").innerText();
assert.match(sm, /q[\s\S]*-3[\s\S]*r[\s\S]*-1[\s\S]*s[\s\S]*-1[\s\S]*lt[\s\S]*true/);
ok("read: signed ints and bool (-7 / 2 = -3, -7 % 2 = -1, -7 >> 3 = -1)");
await query(c, ["1", "0"]);
await c.locator(".res.bad").waitFor();
assert.match(await c.locator(".res.bad").innerText(), /Panic\(0x12: division or modulo by zero\)/);
ok("read: Panic(0x12) decoded");
c = await fn(p, "read", "topHolders");
await query(c, ["5"]);
await c.locator(".res ol.arr").first().waitFor();
assert.match(await c.locator(".res").innerText(), new RegExp(low160(a0).slice(2, 10), "i"));
ok("read: dynamic arrays of addresses and uints");
c = await fn(p, "read", "checkpoints");
await query(c, ["0"]);
await c.locator(".res dl.outs").waitFor();
assert.match(await c.locator(".res").innerText(), /seq[\s\S]*0[\s\S]*total[\s\S]*1,000,000/);
ok("read: public struct getter (named outputs)");
c = await fn(p, "read", "digest");
await query(c, ["0x1234", "1"]);
await c.locator(".res .hexv").waitFor();
ok("read: bytes input, bytes32 result");
await query(c, ["0x123", "1"]);
await c.locator(".note.err").first().waitFor();
ok("read: input validation (odd hex)");
if (shots) for (const [t, w] of [["light", 1280], ["dark", 1280], ["light", 375], ["dark", 375]]) {
  const q = await open("/contracts/devnet-token/#read", { theme: t, width: w });
  const cc = await fn(q, "read", "topHolders");
  await query(cc, ["3"]);
  await cc.locator(".res").waitFor();
  const cd = await fn(q, "read", "signedMath");
  await query(cd, ["-7", "2"]);
  await cd.locator(".res").waitFor();
  await q.waitForTimeout(400);
  await q.screenshot({ path: `${shots}/token-read-${t}-${w}.png`, fullPage: true });
  await q.close();
}

// ---------------------------------------------------------------- write
await p.click("#t-write");
await p.click(".signer .btn");
await p.click(".wbtn.dev");
await p.waitForSelector(".signer .dot.ok");
ok("write: devnet signer connected");
c = await fn(p, "write", "transfer");
assert.match(await c.locator(".factions").innerText(), /Starknet entry point transfer/);
await query(c, [a1, "1.5e18"]);
await c.locator(".pill.ok").waitFor({ timeout: 60000 });
await c.locator(".ev .evn:text-is('Transfer')").waitFor();
assert.match(await c.locator(".ev").innerText(), /1,500,000,000,000,000,000/);
ok("write: typed transfer succeeded, Transfer event decoded");
await query(c, [a1, "5e30"]);
await c.locator(".res.bad:has-text('Would revert')").waitFor({ timeout: 30000 });
assert.match(await c.locator(".res.bad").innerText(), /InsufficientBalance\(0x[0-9a-fA-F]{40}, \d+, 5000000000000000000000000000000\)/);
ok("write: preflight shows the custom error InsufficientBalance before signing");
if (shots) await p.screenshot({ path: `${shots}/token-write-light-1280.png`, fullPage: true });

// ---------------------------------------------------------------- events
await p.click("#t-events");
await p.waitForSelector("#x-events .ev");
const evText = await p.locator("#x-events .evlist").innerText();
assert.match(evText, /Transfer/);
const count = await p.locator("#x-events .evlist > .ev").count();
assert.ok(count >= 2, `expected the mint and the transfer, got ${count}`);
ok(`events: ${count} decoded, newest first`);
await p.selectOption("#x-events select", { label: "Approval(address,address,uint256)" });
await p.waitForSelector("#x-events .empty");
ok("events: filter by event (topic0 key filter) leaves none");
await p.close();

// ---------------------------------------------------------------- Counter
p = await open("/contracts/devnet-counter/#write");
await p.click(".signer .btn");
await p.click(".wbtn.dev");
await p.waitForSelector(".signer .dot.ok");
c = await fn(p, "write", "increment");
await c.locator("button[type=submit]").click();
await c.locator(".pill.ok").waitFor({ timeout: 60000 });
assert.match(await c.locator(".ev").innerText(), /Incremented[\s\S]*by[\s\S]*0x[0-9a-fA-F]{40}[\s\S]*newCount[\s\S]*\d/);
ok("write: Counter.increment, Incremented(by, newCount) decoded");
c = await fn(p, "write", "add");
await query(c, ["0x" + "f".repeat(64)]);
await c.locator(".res.bad:has-text('Would revert')").waitFor({ timeout: 30000 });
assert.match(await c.locator(".res.bad").innerText(), /Panic\(0x11: arithmetic overflow or underflow\)/);
ok("write: preflight decodes Panic(0x11)");
await c.locator("button:has-text('Send anyway')").click();
await c.locator(".pill.bad, .res.bad:has-text('Not sent')").first().waitFor({ timeout: 60000 });
const sent = await c.locator(".out").innerText();
assert.match(sent, /Panic\(0x11/);
ok("write: send anyway: revert reason decoded from the " + (/Not sent/.test(sent) ? "signer's error" : "receipt"));
await p.close();

// ---------------------------------------------------------------- payable (Piggy)
p = await open("/contracts/devnet-piggy/#write");
await p.click(".signer .btn");
await p.click(".wbtn.dev");
await p.waitForSelector(".signer .dot.ok");
c = await fn(p, "write", "deposit");
await c.locator(".ty:has-text('ETH')").waitFor();
await c.locator("input[id^=v-]").fill("0.01");
await c.locator("button[type=submit]").click();
await c.locator(".pill.ok").waitFor({ timeout: 60000 });
assert.match(await c.locator(".out").innerText(), /2 calls in one transaction/);
assert.deepEqual(await c.locator(".callv code:not(.raw)").allTextContents(), ["approve", "__evm_call_value"]);
assert.match(await c.locator(".ev").innerText(), /Deposited[\s\S]*amount[\s\S]*10,000,000,000,000,000/);
ok("write: payable deposit{value: 0.01 ETH} via approve + __evm_call_value, Deposited decoded");
c = await fn(p, "write", "withdraw");
await query(c, ["1e30"]);
await c.locator(".res.bad:has-text('Would revert')").waitFor({ timeout: 30000 });
assert.match(await c.locator(".res.bad").innerText(), /Error\("not that much"\)/);
ok("write: preflight decodes Error(string)");
await p.click("#t-read");
c = await fn(p, "read", "deposits");
await query(c, [a0]);
await c.locator(".res dd").waitFor();
assert.match(await c.locator(".res dd").innerText(), /\d/);
ok("read: deposits(account) after the deposit");
await p.close();

// ---------------------------------------------------------------- search
p = await open("/");
await p.keyboard.press("/");
await p.keyboard.type("0x3a3404e3");
await p.waitForSelector("#gres a");
assert.match(await p.locator("#gres").innerText(), /Token[\s\S]*EVM alias/);
ok("search: EVM alias prefix finds Token");
await p.fill("#gq", "counter");
await p.waitForSelector("#gres a:has-text('Counter')");
await p.keyboard.press("Enter");
await p.waitForURL(/devnet-counter/);
ok("search: name, Enter opens the page");
await p.fill("#gq", "0x" + "0".repeat(40));
await p.waitForSelector("#gres p:has-text('No contract')");
ok("search: unknown address says so");
await p.close();

// ---------------------------------------------------------------- screenshots
if (shots) {
  for (const t of ["light", "dark"]) for (const w of [1280, 375]) {
    for (const tab of ["overview", "events", "write"]) {
      const q = await open(`/contracts/devnet-token/${tab === "overview" ? "" : "#" + tab}`, { theme: t, width: w });
      await q.waitForTimeout(1800);
      if (tab === "write") {
        await fn(q, "write", "transfer");
      }
      await q.screenshot({ path: `${shots}/token-${tab}-${t}-${w}.png`, fullPage: true });
      await q.close();
    }
    const s = await open("/", { theme: t, width: w });
    if (w < 700) await s.click(".gopen");
    else await s.click("#gq");
    await s.keyboard.type("to");
    await s.waitForSelector("#gres a");
    await s.screenshot({ path: `${shots}/search-${t}-${w}.png` });
    await s.close();
  }
}

await browser.close();
if (errors.length) {
  console.log("page errors:\n" + errors.join("\n"));
  process.exit(1);
}
console.log(`all ${n} checks passed`);
