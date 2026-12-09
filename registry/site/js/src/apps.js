// hyperdrive registry: the /apps/ pages. Each app is ordinary ethers v6 code
// over the EIP-1193 provider in eip1193.js, which turns EVM JSON-RPC into
// Starknet calls of the hyperdrive contracts and invokes through a Starknet
// wallet. This entry is small: it reads the page's config, sets up the
// provider and the wallet bar, then loads the app (and ethers) lazily.

import { Rpc } from "./rpc.js";
import { StarknetEip1193, announce } from "./eip1193.js";
import { checksum } from "./abi.js";
import * as F from "./felt.js";
import { h, copyBtn, short } from "./ui.js";

const APPS = {
  token: () => import("./apps/token.js"),
  vault: () => import("./apps/vault.js"),
  morpho: () => import("./apps/morpho.js"),
  uniswap: () => import("./apps/uniswap.js"),
  governance: () => import("./apps/governance.js"),
  ens: () => import("./apps/ens.js"),
  seaport: () => import("./apps/seaport.js"),
};

async function main() {
  const el = document.getElementById("hd-app");
  if (!el) return;
  const cfg = JSON.parse(el.textContent);
  const net = cfg.network;
  const rpc = new Rpc(net.rpc);
  const shim = new StarknetEip1193({ rpc, registry: net.registry, chainId: net.chain_id, valueToken: net.value_token });
  // For other EVM code on this page (devtools, scripts): window.hdEthereum
  // and EIP-6963 discovery. window.ethereum is left to the user's wallet.
  window.hdEthereum = shim;
  announce(shim);
  const env = { cfg, net, rpc, shim, listeners: new Set() };
  env.onAccount = (fn) => env.listeners.add(fn);
  shim.on("accountsChanged", () => env.listeners.forEach((fn) => fn()));
  const bar = document.getElementById("app-wallet");
  if (bar) bar.replaceChildren(walletBar(env));
  const box = document.getElementById("app-main");
  const load = APPS[cfg.app];
  if (!box || !load) return;
  try {
    const mod = await load();
    await mod.mount(box, env);
  } catch (e) {
    box.replaceChildren(h("p", { class: "note err" }, `The app could not start: ${e.message || e}`));
    throw e;
  }
}

function walletBar(env) {
  const { shim, net } = env;
  const bar = h("div", { class: "signer" });
  const render = () => {
    const s = shim.signer;
    if (s) {
      const wrong = s.chainId && net.chain_id && BigInt(s.chainId) !== BigInt(net.chain_id);
      const evm = checksum(BigInt(s.address) & ((1n << 160n) - 1n));
      bar.replaceChildren(
        h("span", { class: "dot ok", "aria-hidden": "true" }),
        h("span", null, s.name, " "), h("span", { class: "mono", title: F.hex64(s.address) }, short(F.hex64(s.address))), copyBtn(F.hex64(s.address), "Starknet account address"),
        h("span", { class: "faint sm" }, "msg.sender "), h("span", { class: "mono sm", title: evm }, short(evm)), copyBtn(evm, "EVM address"),
        ...(wrong ? [h("span", { class: "vbad sm" }, `wallet is on another network; switch it to ${net.name}`)] : []),
        h("button", { type: "button", class: "lnk", onclick: () => { shim.setSigner(null); render(); } }, "Disconnect"),
      );
      return;
    }
    const menu = h("div", { class: "wallets" });
    const btn = h("button", { type: "button", class: "btn primary sm" }, "Connect wallet");
    btn.addEventListener("click", async () => {
      menu.replaceChildren();
      const { wallets, connect } = await import("./wallet.js");
      const ws = wallets();
      for (const w of ws) {
        menu.append(h("button", { type: "button", class: "wbtn", onclick: async () => {
          try {
            const signer = await connect(w, net.chain_id);
            shim.setSigner(signer);
            signer.onchange = () => { shim.emit("accountsChanged", shim.accountsList()); render(); };
            render();
          } catch (e) {
            menu.append(h("p", { class: "note err" }, `Not connected: ${e.message || e}`));
          }
        } }, w.icon ? h("img", { src: w.icon, alt: "", width: "20", height: "20" }) : null, w.name));
      }
      if (!ws.length) menu.append(h("p", { class: "faint sm" }, "No Starknet wallet found in this browser. Install Ready (formerly Argent X) or Braavos, then reload."));
      if (net.dev && window.__hdDevSigner) {
        menu.append(h("button", { type: "button", class: "wbtn dev", onclick: async () => {
          try {
            shim.setSigner(await window.__hdDevSigner.signer(net.rpc[0], 0));
            render();
          } catch (e) {
            menu.append(h("p", { class: "note err" }, `Devnet account: ${e.message}`));
          }
        } }, "Devnet account #0 (local testing only)"));
      }
    });
    bar.replaceChildren(btn, h("span", { class: "faint sm" }, `Reads need no wallet. Connect a Starknet wallet on ${net.name} to send.`), menu);
  };
  shim.requestSigner = null;
  render();
  return bar;
}

main();
