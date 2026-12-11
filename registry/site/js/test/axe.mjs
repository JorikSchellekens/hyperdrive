// axe-core checks for the e2e suites (axe-core is a pinned devDependency;
// its axe.min.js is injected into the page under test).
//
//   const v = await axeRun(page)          // WCAG 2.0/2.1/2.2 A and AA violations
//   await axeCheck(page, "label")         // throws when there is one
//
// Each violation is reported as "<rule>: <target> (<summary>)".

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const AXE = readFileSync(new URL("../node_modules/axe-core/axe.min.js", import.meta.url), "utf8");
const TAGS = ["wcag2a", "wcag2aa", "wcag21a", "wcag21aa", "wcag22aa"];

export async function axeRun(page, opts = {}) {
  if (!(await page.evaluate(() => !!window.axe))) await page.addScriptTag({ content: AXE });
  const res = await page.evaluate(async ({ tags, exclude }) => {
    const r = await window.axe.run({ exclude: exclude || [] }, { runOnly: { type: "tag", values: tags }, resultTypes: ["violations"] });
    return r.violations.map((v) => ({ id: v.id, impact: v.impact, help: v.help, nodes: v.nodes.map((n) => ({ target: n.target.join(" "), summary: (n.failureSummary || "").split("\n").slice(1, 2).join(" ").trim() })) }));
  }, { tags: TAGS, exclude: opts.exclude });
  return res;
}

export function axeLines(violations, max = 4) {
  const out = [];
  for (const v of violations) for (const n of v.nodes.slice(0, max)) out.push(`${v.id}: ${n.target} (${n.summary})`);
  return out;
}

export async function axeCheck(page, label = "", opts = {}) {
  const v = await axeRun(page, opts);
  assert.deepEqual(axeLines(v), [], `${label}: axe-core WCAG A/AA violations`);
}
