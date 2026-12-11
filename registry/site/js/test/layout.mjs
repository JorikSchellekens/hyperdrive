// Layout assertions for the e2e suites (playwright pages):
//
//   await desktopLayout(page)   // 1440 x 900: one-row app header, the app's
//                               // first control above the fold, no overflow
//   await mobileLayout(page)    // 390 x 844: nothing wider than the screen
//   await headerLayout(page)    // 360, 390, 430, 768, 1024, 1440: the site
//                               // header on one row with the network switch
//
// Each resizes the page, waits a frame and throws an assertion error that
// names the offending element.

import assert from "node:assert/strict";

const settle = (page) => page.evaluate(() => new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(r))));

/// Elements that stick out past the viewport, not counting those inside a
/// horizontal scroller (tables in .table scroll inside their frame) or in
/// a decorative clip (the hero glow).
async function overflowing(page) {
  return page.evaluate(() => {
    const w = document.documentElement.clientWidth;
    const scrolls = (el) => {
      for (let p = el.parentElement; p && p !== document.body; p = p.parentElement) {
        const ox = getComputedStyle(p).overflowX;
        if (ox === "auto" || ox === "scroll" || ox === "hidden" || ox === "clip") return true;
      }
      return false;
    };
    const out = [];
    for (const el of document.querySelectorAll("header.top *, main *")) {
      const r = el.getBoundingClientRect();
      if (!r.width || !r.height) continue;
      if (r.right > w + 1 && !scrolls(el)) out.push(`${el.tagName.toLowerCase()}.${String(el.className).trim().replace(/\s+/g, ".")} right=${Math.round(r.right)}`);
    }
    return { doc: document.documentElement.scrollWidth, w, out: out.slice(0, 5) };
  });
}

/// The site header: one row 60 px tall, no item over another, the network
/// switch inside the screen.
async function headerChecks(page, label, w) {
  const out = await page.evaluate(() => {
    const wrap = document.querySelector("header.top .wrap");
    if (!wrap) return [];
    const name = (el) => `${el.tagName.toLowerCase()}${el.id ? "#" + el.id : ""}.${String(el.className).trim().replace(/\s+/g, ".")}`;
    const bad = [];
    const hr = wrap.getBoundingClientRect();
    if (hr.height > 61) bad.push(`the header is ${Math.round(hr.height)}px tall`);
    const els = [...wrap.querySelectorAll(":scope > *, nav.main > *")].filter((el) => el.tagName !== "NAV" && el.getBoundingClientRect().width > 0);
    for (let i = 1; i < els.length; i++) {
      const a = els[i - 1].getBoundingClientRect(), b = els[i].getBoundingClientRect();
      if (b.left < a.right - 0.5) bad.push(`${name(els[i])} overlaps ${name(els[i - 1])}`);
      if (Math.abs((a.top + a.bottom) / 2 - (b.top + b.bottom) / 2) > 2) bad.push(`${name(els[i])} is off the header row`);
    }
    const nb = document.getElementById("netbtn");
    const r = nb && nb.getBoundingClientRect();
    if (!r || !r.width) bad.push("no network switch");
    else if (r.right > document.documentElement.clientWidth) bad.push(`the network switch ends at ${Math.round(r.right)}px`);
    return bad;
  });
  assert.deepEqual(out, [], `${label} ${w}: site header`);
}

/// The header at 360, 390, 430, 768, 1024 and 1440 px: one row with the
/// network switch, nothing past the right edge, and on app pages the wallet
/// control on the title row. Restores the viewport.
export async function headerLayout(page, label = "", widths = [360, 390, 430, 768, 1024, 1440]) {
  const vp = page.viewportSize();
  for (const w of widths) {
    await page.setViewportSize({ width: w, height: w < 600 ? 844 : w < 1200 ? 1024 : 900 });
    await settle(page);
    const o = await overflowing(page);
    assert.ok(o.doc <= o.w, `${label} ${w}: page is ${o.doc}px wide`);
    assert.deepEqual(o.out, [], `${label} ${w}: elements past the right edge`);
    await headerChecks(page, label, w);
    await compactChecks(page, label, w);
  }
  await page.setViewportSize(vp);
  await settle(page);
}

export async function desktopLayout(page, label = "") {
  await page.setViewportSize({ width: 1440, height: 900 });
  await settle(page);
  await headerChecks(page, label, 1440);
  const o = await overflowing(page);
  assert.ok(o.doc <= o.w, `${label} 1440: page is ${o.doc}px wide`);
  assert.deepEqual(o.out, [], `${label} 1440: elements past the right edge`);
  const head = await page.evaluate(() => {
    const h = document.querySelector(".apphead");
    if (!h) return null;
    const r = h.getBoundingClientRect();
    // The app's first control: a tab, button, input or select in #app-main.
    const first = [...document.querySelectorAll("#app-main nav a, #app-main [role=tab], #app-main button, #app-main input, #app-main select, #app-main a.btn")]
      .find((el) => el.getBoundingClientRect().height > 0);
    const w = document.querySelector("#app-wallet .wchip, #app-wallet button.btn");
    return { h: r.height, bottom: r.bottom + scrollY, first: first ? first.getBoundingClientRect().top + scrollY : null,
      walletTop: w ? w.getBoundingClientRect().top + scrollY : null, top: r.top + scrollY };
  });
  if (head) {
    assert.ok(head.h <= 72, `${label} 1440: the app header is ${Math.round(head.h)}px tall; one row is at most 72`);
    assert.ok(head.walletTop !== null && head.walletTop < head.top + 72, `${label} 1440: the wallet control is not in the header row`);
    assert.ok(head.first !== null && head.first < 900, `${label} 1440: the first control of the app is at ${head.first}px, below the fold (900)`);
  }
}

/// Full-page screenshot for --shots. With HD_SHOT_WIDTHS=360,390,768,...
/// it takes one per width (`<name>-<width>.png`, phones 844 tall, tablets
/// 1024) and restores the viewport; otherwise one at the current size.
export async function snap(page, dir, name) {
  const widths = (process.env.HD_SHOT_WIDTHS || "").split(",").map(Number).filter(Boolean);
  if (!widths.length) return page.screenshot({ path: `${dir}/${name}.png`, fullPage: true });
  const vp = page.viewportSize();
  for (const w of widths) {
    await page.setViewportSize({ width: w, height: w < 600 ? 844 : 1024 });
    await page.waitForTimeout(150);
    await page.screenshot({ path: `${dir}/${name}-${w}.png`, fullPage: true });
  }
  await page.setViewportSize(vp);
}

/// Phone and tablet checks shared by mobileLayout and tabletLayout: the app
/// header keeps the wallet on the title row, no data table scrolls sideways.
async function compactChecks(page, label, w) {
  const r = await page.evaluate(() => {
    const h = document.querySelector(".apphead");
    const wb = document.querySelector("#app-wallet .wchip, #app-wallet button.btn");
    const title = document.querySelector(".ah-id h1");
    const tables = [...document.querySelectorAll("main .table")].filter((t) => t.getBoundingClientRect().height > 0 && t.scrollWidth > t.clientWidth + 1)
      .map((t) => `${String(t.className).trim()} ${t.scrollWidth}/${t.clientWidth}`);
    return {
      head: h ? { top: h.getBoundingClientRect().top, wallet: wb ? wb.getBoundingClientRect() : null, title: title ? title.getBoundingClientRect() : null } : null,
      tables,
    };
  });
  if (r.head && r.head.wallet && r.head.title) {
    const wm = r.head.wallet.top + r.head.wallet.height / 2;
    assert.ok(wm > r.head.title.top - 12 && wm < r.head.title.bottom + 24, `${label} ${w}: the wallet control is not on the app title row`);
    assert.ok(r.head.wallet.right <= w, `${label} ${w}: the wallet control is past the right edge`);
  }
  assert.deepEqual(r.tables, [], `${label} ${w}: tables that scroll sideways`);
}

/// Controls a thumb has to hit, smaller than 40 px tall at 390 px. Copy and "?" help
/// buttons, text links and Max buttons have a larger hit area than their box
/// (a ::before inset in style.css); amount inputs fill a tappable box.
async function smallTargets(page) {
  return page.evaluate(() => {
    const sel = "header.top nav a, header.top button, .apphead button, #app-main button, #app-main a.btn, #app-main .xtabs a, #app-main [role=tab], #app-main select, #app-main input:not([type=checkbox]):not([type=radio]):not([type=range])";
    const out = [];
    for (const el of document.querySelectorAll(sel)) {
      if (el.matches(".copy, .helpq, .lnk, .uni-max, .mmax, .uni-amt, .mamt, .uni-pricebox input, .toast-c") || el.closest(".uni-chart, details:not([open]) > :not(summary), [hidden], .wpop")) continue;
      const r = el.getBoundingClientRect();
      if (!r.width || !r.height || getComputedStyle(el).visibility === "hidden") continue;
      if (r.height < 40) out.push(`${el.tagName.toLowerCase()}.${String(el.className).trim().replace(/\s+/g, ".")} "${el.textContent.trim().slice(0, 20)}" ${Math.round(r.height)}px`);
    }
    return out.slice(0, 6);
  });
}

export async function mobileLayout(page, label = "") {
  await page.setViewportSize({ width: 390, height: 844 });
  await settle(page);
  await headerChecks(page, label, 390);
  const o = await overflowing(page);
  assert.ok(o.doc <= o.w, `${label} 390: page is ${o.doc}px wide`);
  assert.deepEqual(o.out, [], `${label} 390: elements past the right edge`);
  await compactChecks(page, label, 390);
  assert.deepEqual(await smallTargets(page), [], `${label} 390: tap targets under 40 px`);
}

/// mobileLayout then tabletLayout, then back to the page's viewport.
export async function compactLayouts(page, label = "") {
  const vp = page.viewportSize();
  await mobileLayout(page, label);
  await tabletLayout(page, label);
  await page.setViewportSize(vp);
  await settle(page);
}

/// 768 x 1024 (tablet portrait): nothing wider than the screen, the wallet
/// on the title row, no table that scrolls sideways.
export async function tabletLayout(page, label = "") {
  await page.setViewportSize({ width: 768, height: 1024 });
  await settle(page);
  await headerChecks(page, label, 768);
  const o = await overflowing(page);
  assert.ok(o.doc <= o.w, `${label} 768: page is ${o.doc}px wide`);
  assert.deepEqual(o.out, [], `${label} 768: elements past the right edge`);
  await compactChecks(page, label, 768);
}
