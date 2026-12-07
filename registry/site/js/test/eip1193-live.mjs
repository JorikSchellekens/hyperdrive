// Read-only integration test of the EIP-1193 provider against the live
// Sepolia deployments: ethers v6 BrowserProvider over the shim reads
// name, symbol, decimals, totalSupply and balanceOf of deployed ERC20s, a
// revert, logs and a deploy receipt. Sends nothing.
//
//   node test/eip1193-live.mjs [rpc url] [--record]
//
// --record writes every Starknet RPC exchange to test/fixtures/sepolia.json,
// which test/eip1193.test.js replays offline (`npm test`).

import { writeFileSync } from "node:fs";
import { BrowserProvider } from "ethers";
import { Rpc } from "../src/rpc.js";
import { StarknetEip1193 } from "../src/eip1193.js";
import { SEPOLIA, sepoliaChecks } from "./sepolia-cases.mjs";

const args = process.argv.slice(2);
const record = args.includes("--record");
const url = args.find((a) => a.startsWith("http")) || "https://starknet-sepolia-rpc.publicnode.com";

class Recorder extends Rpc {
  constructor(u) {
    super(u);
    this.log = [];
  }
  async call(method, params) {
    try {
      const result = await super.call(method, params);
      this.log.push({ method, params, result });
      return result;
    } catch (e) {
      this.log.push({ method, params, error: { code: e.code, message: e.message, data: e.data } });
      throw e;
    }
  }
  async batch(reqs) {
    // One by one, so every exchange is recorded on its own.
    return Promise.all(reqs.map(([m, p]) => this.call(m, p).catch((e) => e)));
  }
}

const rpc = new Recorder(url);
const shim = new StarknetEip1193({ rpc, registry: SEPOLIA.registry, chainId: SEPOLIA.chainId });
const provider = new BrowserProvider(shim);
let n = 0;
const ok = (what) => console.log(`ok ${++n} ${what}`);

await sepoliaChecks(provider, ok);

if (record) {
  const path = new URL("./fixtures/sepolia.json", import.meta.url);
  writeFileSync(path, JSON.stringify({ recorded: new Date().toISOString(), url, exchanges: rpc.log }, null, 1) + "\n");
  console.log(`recorded ${rpc.log.length} exchanges to test/fixtures/sepolia.json`);
}
