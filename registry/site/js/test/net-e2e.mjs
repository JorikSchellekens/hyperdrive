// The header's network switch (build.py net_switch, static/site.js) on the
// home page and on app pages: entries, the disabled "Coming soon" rows,
// mouse and keyboard open and close, focus return, the phone bottom sheet,
// axe-core on the header and the open menu (the page itself: test:a11y),
// and the header at 360 to 1440 px.
//
//   node test/net-e2e.mjs [site data dir]
//
// Offline: every request that is not to the local server is aborted (app
// pages show their read errors; the header does not depend on them).

import { chromium } from "playwright-core";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, existsSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { headerLayout } from "./layout.mjs";
import { axeCheck } from "./axe.mjs";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const data = args.find((a) => !a.startsWith("--")) || join(SITE, "data");
if (!existsSync(join(data, "index.json"))) {
  console.error(`no ${join(data, "index.json")}: pass the site data dir (hdreg site writes registry/site/data)`);
  process.exit(2);
}
const index = JSON.parse(readFileSync(join(data, "index.json"), "utf8"));
const tmp = mkdtempSync(join(tmpdir(), "hd-net-"));
const out = join(tmp, "dist");
execFileSync("python3", [join(SITE, "build.py"), "--data", data, "--out", out, "--state", join(SITE, "..", "state")], { stdio: ["ignore", "ignore", "inherit"] });

const TYPES = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".json": "application/json", ".png": "image/png", ".webp": "image/webp", ".svg": "image/svg+xml" };
const srv = createServer((req, res) => {
  let p = decodeURIComponent(new URL(req.url, "http://x").pathname);
  if (p.endsWith("/")) p += "index.html";
  const f = join(out, p);
  if (!f.startsWith(out) || !existsSync(f)) { res.writeHead(404); return res.end(); }
  res.writeHead(200, { "content-type": TYPES[extname(f)] || "application/octet-stream" });
  res.end(readFileSync(f));
});
await new Promise((r) => srv.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${srv.address().port}`;

let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);
const browser = await chromium.launch({ channel: "chrome", headless: true });
const errors = [];

async function open(path, { width = 1440, height = 900, theme = "light", touch = false } = {}) {
  const ctx = await browser.newContext({ viewport: { width, height }, colorScheme: theme, hasTouch: touch });
  await ctx.route((url) => !url.href.startsWith(base), (r) => r.abort());
  const page = await ctx.newPage();
  page.on("pageerror", (e) => errors.push(`${path}: ${e.message}`));
  await page.goto(base + path);
  return { page, ctx };
}
const focused = (page) => page.evaluate(() => {
  const a = document.activeElement;
  return a ? (a.id || a.querySelector(".ni-n")?.textContent || a.textContent.trim()) : null;
});

// The rows build.py renders from SITE_NETWORKS, current network first.
assert.equal(index.network, "SN_SEPOLIA", "this suite expects Sepolia site data");
const ROWS = ["Starknet Sepolia", "Starknet mainnet", "Starknet L1 testnet"];
const L1_LINK = "https://www.starknet.io/l1";

const appPaths = ["/apps/uniswap/", "/governance/"].filter((p) => existsSync(join(out, p, "index.html")));
assert.ok(appPaths.length, "no app pages in the build");

for (const path of ["/", ...appPaths]) {
  const { page, ctx } = await open(path);
  const btn = page.locator("#netbtn");
  const pop = page.locator("#netpop");

  // Closed: the current network and the testnet marker.
  assert.match(await btn.innerText(), /Sepolia\s+testnet/);
  assert.equal(await btn.getAttribute("aria-haspopup"), "menu");
  assert.equal(await btn.getAttribute("aria-expanded"), "false");
  assert.ok(await pop.isHidden());

  // Mouse: open, the entries, disabled rows, close on a click outside.
  await btn.click();
  assert.ok(await pop.isVisible());
  assert.equal(await btn.getAttribute("aria-expanded"), "true");
  const items = page.locator("#netmenu [role=menuitemradio]");
  assert.deepEqual(await items.locator(".ni-n").allInnerTexts(), ROWS);
  assert.equal(await items.nth(0).getAttribute("aria-checked"), "true");
  assert.equal(await items.nth(0).getAttribute("aria-disabled"), null);
  assert.match(await items.nth(0).innerText(), /Everything on this site runs here\. Tokens have no value\./);
  for (const i of [1, 2]) {
    assert.equal(await items.nth(i).getAttribute("aria-checked"), "false");
    assert.equal(await items.nth(i).getAttribute("aria-disabled"), "true");
    assert.match(await items.nth(i).innerText(), /Coming soon/);
  }
  assert.match(await items.nth(2).innerText(), /2026-12-09.*public testnet launches/s);
  const link = page.locator("#netmenu a[role=menuitem]");
  assert.equal(await link.innerText(), "StarkWare's announcement");
  assert.equal(await link.getAttribute("href"), L1_LINK);
  assert.match(await page.locator("#netpop .netfoot").innerText(), /^Sepolia only for now\. Mainnet deployment needs a governance-approved plan\.$/);
  for (const i of [0, 1, 2]) assert.ok((await items.nth(i).boundingBox()).height >= 44, `${path}: row ${i} is under 44 px`);
  assert.ok((await link.boundingBox()).height >= 44, `${path}: the announcement link is under 44 px`);
  // A disabled row does nothing: the menu stays open, Sepolia stays checked.
  await items.nth(1).click({ force: true });
  assert.ok(await pop.isVisible());
  assert.equal(await items.nth(1).getAttribute("aria-checked"), "false");
  assert.equal(await items.nth(0).getAttribute("aria-checked"), "true");
  await axeCheck(page, `${path} menu open`, { exclude: [["#main"]] });
  await page.mouse.click(5, 400);
  assert.ok(await pop.isHidden());
  assert.equal(await btn.getAttribute("aria-expanded"), "false");
  ok(`${path}: Sepolia testnet in the header; the menu lists Sepolia (checked), mainnet and L1 testnet (disabled, Coming soon), the announcement and the footer line; 44 px rows; axe clean open; outside click closes`);

  // Keyboard: Enter opens on the checked row, arrows wrap, Home and End,
  // Escape and Tab close and return focus to the button.
  await btn.focus();
  await page.keyboard.press("Enter");
  assert.ok(await pop.isVisible());
  assert.equal(await focused(page), "Starknet Sepolia");
  await page.keyboard.press("ArrowDown");
  assert.equal(await focused(page), "Starknet mainnet");
  await page.keyboard.press("Enter");
  assert.ok(await pop.isVisible(), "Enter on a disabled row keeps the menu open");
  await page.keyboard.press("End");
  assert.equal(await focused(page), "StarkWare's announcement");
  await page.keyboard.press("ArrowDown");
  assert.equal(await focused(page), "Starknet Sepolia");
  await page.keyboard.press("ArrowUp");
  assert.equal(await focused(page), "StarkWare's announcement");
  await page.keyboard.press("Home");
  assert.equal(await focused(page), "Starknet Sepolia");
  await page.keyboard.press("Escape");
  assert.ok(await pop.isHidden());
  assert.equal(await focused(page), "netbtn");
  await page.keyboard.press("ArrowUp");
  assert.ok(await pop.isVisible());
  assert.equal(await focused(page), "StarkWare's announcement");
  await page.keyboard.press("Tab");
  assert.ok(await pop.isHidden());
  assert.equal(await focused(page), "netbtn");
  await page.keyboard.press(" ");
  assert.ok(await pop.isVisible());
  await page.keyboard.press("Enter");
  assert.ok(await pop.isHidden(), "Enter on the current network closes the menu");
  assert.equal(await focused(page), "netbtn");
  ok(`${path}: keyboard: Enter, Space and the arrows open; arrows, Home and End move and wrap; Escape, Tab and the current row close with focus back on the button`);

  // The header at 360 to 1440 px; on app pages the wallet stays on the title row.
  await headerLayout(page, path);
  ok(`${path}: header on one row with the switch at 360, 390, 430, 768, 1024 and 1440 px, nothing past the right edge${path === "/" ? "" : ", the wallet on the title row"}`);
  await ctx.close();
}

// Phone: a compact pill that opens the bottom sheet; dark theme.
for (const path of ["/", appPaths[0]]) {
  const { page, ctx } = await open(path, { width: 390, height: 844, theme: "dark", touch: true });
  const btn = page.locator("#netbtn");
  const b = await btn.boundingBox();
  assert.ok(b.height >= 44 && b.x + b.width <= 390, `${path} 390: the switch is ${Math.round(b.height)} px tall, ends at ${Math.round(b.x + b.width)}`);
  // Shows "Sepolia"; the testnet tag and the chevron are for screen readers only.
  assert.ok((await btn.locator(".nn").boundingBox()).width > 20);
  assert.ok((await btn.locator(".nt").boundingBox()).width <= 1);
  assert.match(await btn.evaluate((el) => el.textContent), /Network: Sepolia testnet/);
  await btn.tap();
  await page.waitForTimeout(400); // the sheet slides up (.22 s)
  const s = await page.locator("#netpop").boundingBox();
  assert.ok(Math.abs(s.y + s.height - 844) <= 1 && s.x === 0 && Math.round(s.width) === 390, `${path} 390: the menu is not a bottom sheet: ${JSON.stringify(s)}`);
  await axeCheck(page, `${path} 390 dark menu open`, { exclude: [["#main"]] });
  await page.keyboard.press("Escape");
  assert.ok(await page.locator("#netpop").isHidden());
  ok(`${path} 390 dark: "Sepolia" pill, 44 px; the menu is a bottom sheet; axe clean; Escape closes`);
  await ctx.close();
}

assert.deepEqual(errors, [], "page errors");
await browser.close();
srv.close();
rmSync(tmp, { recursive: true, force: true });
console.log(`${n} checks passed`);
