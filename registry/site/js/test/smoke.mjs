// Quick look: open a page, print console errors, screenshot.
//   node test/smoke.mjs http://127.0.0.1:8078/contracts/devnet-token/ out.png [dark] [width]
import { chromium } from "playwright-core";

const [url, out, theme = "light", width = "1280"] = process.argv.slice(2);
const browser = await chromium.launch({ channel: "chrome", headless: true });
const page = await browser.newPage({ viewport: { width: Number(width), height: 900 }, colorScheme: theme });
page.on("console", (m) => { if (m.type() === "error" || m.type() === "warning") console.log("console", m.type(), m.text()); });
page.on("pageerror", (e) => console.log("pageerror", e.message));
await page.goto(url);
await page.waitForTimeout(2500);
console.log("scrollWidth", await page.evaluate(() => document.documentElement.scrollWidth), "viewport", width);
const wide = await page.evaluate(() => [...document.querySelectorAll("body *")].filter((e) => e.getBoundingClientRect().right > innerWidth + 1).slice(0, 5).map((e) => e.tagName + "." + e.className));
console.log("wide", wide);
await page.screenshot({ path: out, fullPage: true });
await browser.close();
