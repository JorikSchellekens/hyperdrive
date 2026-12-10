// static/style.css must be balanced: an unclosed block (b5a5da5: two
// @media blocks left open) silently swallows every rule after it, which
// left Morpho and Seaport unstyled on desktop.

import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const CSS = new URL("../../static/style.css", import.meta.url);

/// Brace depth after each line, ignoring comments and strings.
export function depths(css) {
  const out = [];
  let depth = 0, i = 0, line = 1, min = 0;
  while (i < css.length) {
    const c = css[i];
    if (c === "/" && css[i + 1] === "*") {
      const end = css.indexOf("*/", i + 2);
      const chunk = css.slice(i, end < 0 ? css.length : end + 2);
      line += (chunk.match(/\n/g) || []).length;
      i += chunk.length;
      continue;
    }
    if (c === '"' || c === "'") {
      let j = i + 1;
      while (j < css.length && css[j] !== c) j += css[j] === "\\" ? 2 : 1;
      i = j + 1;
      continue;
    }
    if (c === "{") depth++;
    else if (c === "}") depth--;
    else if (c === "\n") { out.push([line, depth]); line++; }
    if (depth < min) min = depth;
    i++;
  }
  return { depth, min, lines: out };
}

test("style.css: every { has its }", () => {
  const { depth, min, lines } = depths(readFileSync(CSS, "utf8"));
  assert.ok(min >= 0, "a } closes more than was opened");
  // Where a block was left open: the last line that starts a top-level rule while still nested.
  const open = depth ? lines.filter(([, d], k) => d > 0 && k > 0 && lines[k - 1][1] === 0).map(([l]) => l).slice(-3) : [];
  assert.equal(depth, 0, `brace depth at the end is ${depth}; blocks opened near lines ${open.join(", ")} are not closed`);
});

test("depths: catches an unclosed @media", () => {
  assert.equal(depths("a{b:c}\n@media (x){\n.d{e:f}\n").depth, 1);
  assert.equal(depths("/* { */ a{content:\"}\"}\n").depth, 0);
});
