// Bundle the explorer's browser code with the pinned esbuild (package.json).
//
//   cd registry/site/js && npm ci && npm run bundle
//
// Writes registry/site/static/x/ (explorer and apps entries + lazily loaded
// chunks, ES modules) and registry/site/static/devsigner.js (dev builds only, see
// build.py --dev-signer). The outputs are committed, so building the site
// needs only Python.

import { build } from "esbuild";
import { rmSync, statSync, readdirSync } from "node:fs";
import { gzipSync } from "node:zlib";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const out = new URL("../static/x/", import.meta.url).pathname;
rmSync(out, { recursive: true, force: true });

const common = { bundle: true, minify: !process.env.HD_DEBUG, target: ["es2020"], legalComments: "eof", logLevel: "warning" };

await build({
  ...common,
  entryPoints: { explorer: "src/explorer.js", apps: "src/apps.js", port: "src/port.js" },
  outdir: out,
  format: "esm",
  splitting: true,
  chunkNames: "c-[hash]",
  // No remote code at run time: see src/no-metamask.js.
  alias: { "@starknet-io/get-starknet-virtual-wallet/metamask": "./src/no-metamask.js" },
});

await build({
  ...common,
  entryPoints: ["src/devsigner.js"],
  outfile: new URL("../static/devsigner.js", import.meta.url).pathname,
  format: "iife",
});

const sizes = (dir) => readdirSync(dir).map((f) => join(dir, f));
for (const f of [...sizes(out), new URL("../static/devsigner.js", import.meta.url).pathname]) {
  const b = readFileSync(f);
  console.log(`${f.replace(/.*static\//, "static/")}: ${(statSync(f).size / 1024).toFixed(1)} KiB, ${(gzipSync(b).length / 1024).toFixed(1)} KiB gzip`);
}
