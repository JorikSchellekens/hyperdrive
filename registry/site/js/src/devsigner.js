// DEV ONLY: sign with starknet-devnet's predeployed accounts, for testing
// the Write tab without a browser wallet. Bundled into static/devsigner.js,
// which build.py copies only with --dev-signer; the explorer offers it only
// on networks marked "dev" in index.json. Never part of a production build.

import { Account, RpcProvider } from "starknet";

async function accounts(rpcUrl) {
  const r = await fetch(rpcUrl, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "devnet_getPredeployedAccounts", params: {} }),
  });
  const j = await r.json();
  if (!j.result) throw new Error("not a starknet-devnet (no devnet_getPredeployedAccounts)");
  return j.result.map((a) => ({ address: a.address, key: a.private_key }));
}

async function signer(rpcUrl, index = 0) {
  const all = await accounts(rpcUrl);
  const a = all[index];
  if (!a) throw new Error(`devnet has ${all.length} predeployed accounts`);
  const provider = new RpcProvider({ nodeUrl: rpcUrl });
  const chainId = await provider.getChainId();
  const acct = new Account({ provider, address: a.address, signer: a.key });
  return {
    kind: "dev",
    name: `Devnet account #${index}`,
    address: a.address,
    chainId,
    async execute(calls) {
      const r = await acct.execute(calls.map((c) => ({ contractAddress: c.contract_address, entrypoint: c.entry_point, calldata: c.calldata })));
      return r.transaction_hash;
    },
  };
}

window.__hdDevSigner = { accounts, signer };
