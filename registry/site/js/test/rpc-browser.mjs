// Does a public Starknet RPC work from a browser page (CORS, methods, batch)?
//   node test/rpc-browser.mjs <page origin to load> <rpc url>
import { chromium } from "playwright-core";

const [origin, rpc] = process.argv.slice(2);
const browser = await chromium.launch({ channel: "chrome", headless: true });
const page = await browser.newPage();
await page.goto(origin);
const out = await page.evaluate(async (rpc) => {
  const post = async (body) => {
    const t = performance.now();
    try {
      const r = await fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) });
      const j = await r.json();
      return { ms: Math.round(performance.now() - t), status: r.status, ok: !j.error && !(Array.isArray(j) && j.some((x) => x.error)), sample: JSON.stringify(j).slice(0, 140) };
    } catch (e) {
      return { error: String(e) };
    }
  };
  const ETH = "0x049d36570d4e46f48e99674bd3fcc84644ddd6b96f7c741b1562b82f9e004dc7";
  const q = (method, params) => ({ jsonrpc: "2.0", id: 1, method, params });
  const head = (await (await fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(q("starknet_blockNumber", [])) })).json()).result;
  const res = {
    specVersion: await post(q("starknet_specVersion", [])),
    call: await post(q("starknet_call", [{ contract_address: ETH, entry_point_selector: "0x361458367e696363fbcc70777d07ebbd2394e89fd0adcaf147faccd1d294d60", calldata: [] }, "latest"])),
    getClassHashAt: await post(q("starknet_getClassHashAt", ["latest", ETH])),
    getEvents_2000_blocks: await post(q("starknet_getEvents", [{ from_block: { block_number: head - 2000 }, to_block: "latest", address: ETH, chunk_size: 100 }])),
    estimateFee_empty: await post(q("starknet_estimateFee", [[], ["SKIP_VALIDATE"], "latest"])),
    getNonce_pre_confirmed: await post(q("starknet_getNonce", ["pre_confirmed", ETH])),
    batch: await post([q("starknet_blockNumber", []), { ...q("starknet_chainId", []), id: 2 }]),
    simulateTransactions: await post(q("starknet_simulateTransactions", ["latest", [], ["SKIP_VALIDATE"]])),
  };
  const t = performance.now();
  const burst = await Promise.all(Array.from({ length: 30 }, () => fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(q("starknet_blockNumber", [])) }).then((r) => r.status, (e) => String(e))));
  res.burst30 = { statuses: [...new Set(burst)], ms: Math.round(performance.now() - t) };
  return res;
}, rpc);
console.log(JSON.stringify(out, null, 1));
await browser.close();
