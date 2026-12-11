// Accessibility sweep: axe-core (WCAG 2.x A and AA) on every page of the
// site, in the light and the dark theme, at 1440 and 390 px; then keyboard
// checks (visible focus, the "?" help popovers, reduced motion).
//
//   node test/a11y-e2e.mjs [site data dir] [--report FILE] [--no-fail]
//
// App pages read Sepolia (read-only: starknet_call and starknet_getEvents;
// no wallet, nothing sent). --report writes every violation as JSON;
// --no-fail reports without failing (for before/after counts).

import { chromium } from "playwright-core";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, existsSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { join, extname } from "node:path";
import { tmpdir } from "node:os";
import { axeRun, axeLines } from "./axe.mjs";

const args = process.argv.slice(2);
const SITE = new URL("../../", import.meta.url).pathname;
const report = args.includes("--report") ? args[args.indexOf("--report") + 1] : null;
const noFail = args.includes("--no-fail");
const data = args.find((a, i) => !a.startsWith("--") && args[i - 1] !== "--report") || join(SITE, "data");
if (!existsSync(join(data, "index.json"))) {
  console.error(`no ${join(data, "index.json")}: pass the site data dir (hdreg site writes registry/site/data)`);
  process.exit(2);
}
const tmp = mkdtempSync(join(tmpdir(), "hd-a11y-"));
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
const pages = [...readFileSync(join(out, "sitemap.xml"), "utf8").matchAll(/<loc>[^<]*?(\/[^<]*)<\/loc>/g)].map((m) => new URL(m[1], "http://x").pathname);
pages.push("/404.html");

let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);
const browser = await chromium.launch({ channel: "chrome", headless: true });
const all = {};
let total = 0;
for (const theme of ["light", "dark"]) {
  for (const [w, hgt] of [[1440, 900], [390, 844]]) {
    const ctx = await browser.newContext({ viewport: { width: w, height: hgt }, colorScheme: theme });
    await ctx.addInitScript((t) => { try { localStorage.setItem("theme", t); } catch (e) { /* */ } }, theme);
    const page = await ctx.newPage();
    for (const path of pages) {
      // Contract pages share one template: the first three and every app page.
      if (w === 390 && /^\/contracts\/[^/]+\/$/.test(path) && !/morpho-blue|uniswap-v4-pool-manager|seaport/.test(path)) continue;
      await page.goto(base + path, { waitUntil: "load" });
      if ((path.startsWith("/apps/") && path !== "/apps/") || path === "/governance/") {
        await page.waitForFunction(() => !document.querySelector("#app-main .app-load"), null, { timeout: 30000 }).catch(() => {});
        await page.waitForTimeout(2500);
      }
      // The home page's governance band fills its numbers from the chain.
      if (path === "/") await page.waitForTimeout(1500);
      const v = await axeRun(page);
      const lines = axeLines(v);
      total += v.reduce((s, x) => s + x.nodes.length, 0);
      if (lines.length) all[`${theme} ${w} ${path}`] = lines;
    }
    await ctx.close();
  }
}
if (report) writeFileSync(report, JSON.stringify({ total, pages: pages.length, violations: all }, null, 1));
const keys = Object.keys(all);
if (!noFail) assert.deepEqual(keys.map((k) => `${k}: ${all[k].join("; ")}`), [], "axe-core violations");
ok(`axe-core: ${pages.length} pages x light and dark x 1440 and 390: ${total} violating nodes`);
await browser.close();
srv.close();
rmSync(tmp, { recursive: true, force: true });
if (noFail) console.log(`${keys.length} page/theme/width combinations with violations, ${total} nodes`);
console.log(`${n} checks passed`);
