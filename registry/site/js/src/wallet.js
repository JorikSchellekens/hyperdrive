// Starknet wallets through get-starknet (wallet standard + injected
// window.starknet_* objects: Ready (Argent X), Braavos, ...; Cartridge
// Controller through cartridge.js, which hands over the same wallet-standard
// object). A signer is
// { name, icon, address, chainId, execute(calls) -> tx hash }, where calls
// are { contract_address, entry_point, calldata: hex[] }.

import { createStore } from "@starknet-io/get-starknet-core";

let store;

export function wallets() {
  if (!store) store = createStore({ eip1193Adapters: [] });
  store._refreshInjectedWallets();
  return store.getWallets();
}

export function onWallets(cb) {
  if (!store) wallets();
  return store.subscribe(cb);
}

function api(w) {
  return w.features["starknet:walletApi"];
}

/// opts.silent: reconnect without opening the wallet's UI; rejects when the
/// wallet has no account connected to this site.
export async function connect(w, chainId, opts = {}) {
  const req = (type, params) => api(w).request(params === undefined ? { type } : { type, params });
  const accounts = await req("wallet_requestAccounts", opts.silent ? { silent_mode: true } : {});
  if (!accounts || !accounts.length) throw new Error("the wallet returned no account");
  let chain = await req("wallet_requestChainId");
  if (chainId && BigInt(chain) !== BigInt(chainId)) {
    try {
      await req("wallet_switchStarknetChain", { chainId });
      chain = await req("wallet_requestChainId");
    } catch (e) { /* leave it: the UI reports the mismatch */ }
  }
  const signer = {
    kind: "wallet",
    name: w.name,
    icon: w.icon,
    address: accounts[0],
    chainId: chain,
    async execute(calls) {
      const r = await req("wallet_addInvokeTransaction", { calls });
      return r.transaction_hash;
    },
    async declare(contract_class, compiled_class_hash) {
      const r = await req("wallet_addDeclareTransaction", { compiled_class_hash, contract_class });
      return r.transaction_hash;
    },
    async refresh() {
      const a = await req("wallet_requestAccounts", { silent_mode: true });
      if (a && a.length) signer.address = a[0];
      signer.chainId = await req("wallet_requestChainId");
    },
  };
  try {
    const ev = w.features["standard:events"];
    if (ev) ev.on("change", () => signer.refresh().then(() => signer.onchange && signer.onchange(), () => {}));
  } catch (e) { /* optional */ }
  return signer;
}
