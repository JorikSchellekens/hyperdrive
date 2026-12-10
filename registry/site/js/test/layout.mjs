// Layout assertions for the e2e suites (playwright pages):
//
//   await desktopLayout(page)   // 1440 x 900: one-row app header, the app's
//                               // first control above the fold, no overflow
//   await mobileLayout(page)    // 390 x 844: nothing wider than the screen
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

export async function desktopLayout(page, label = "") {
  await page.setViewportSize({ width: 1440, height: 900 });
  await settle(page);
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
    const w = document.querySelector("#app-wallet button");
    return { h: r.height, bottom: r.bottom + scrollY, first: first ? first.getBoundingClientRect().top + scrollY : null,
      walletTop: w ? w.getBoundingClientRect().top + scrollY : null, top: r.top + scrollY };
  });
  if (head) {
    assert.ok(head.h <= 72, `${label} 1440: the app header is ${Math.round(head.h)}px tall; one row is at most 72`);
    assert.ok(head.walletTop !== null && head.walletTop < head.top + 72, `${label} 1440: the wallet control is not in the header row`);
    assert.ok(head.first !== null && head.first < 900, `${label} 1440: the first control of the app is at ${head.first}px, below the fold (900)`);
  }
}

export async function mobileLayout(page, label = "") {
  await page.setViewportSize({ width: 390, height: 844 });
  await settle(page);
  const o = await overflowing(page);
  assert.ok(o.doc <= o.w, `${label} 390: page is ${o.doc}px wide`);
  assert.deepEqual(o.out, [], `${label} 390: elements past the right edge`);
}
