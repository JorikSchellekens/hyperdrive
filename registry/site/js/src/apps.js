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

// localStorage key: "controller" while a Cartridge Controller account is
// connected, so a reload reconnects it without opening its window.
const LAST = "hd-wallet";
const store = {
  get: () => { try { return localStorage.getItem(LAST); } catch (e) { return null; } },
  set: (v) => { try { v ? localStorage.setItem(LAST, v) : localStorage.removeItem(LAST); } catch (e) { /* storage off */ } },
};

function walletBar(env) {
  const { shim, net } = env;
  const bar = h("div", { class: "signer" });
  const use = (signer) => {
    shim.setSigner(signer);
    signer.onchange = () => { shim.emit("accountsChanged", shim.accountsList()); render(); };
    render();
  };
  // Cartridge Controller: cartridge.js and @cartridge/controller load on
  // the first click (or on a reload after a Controller connection).
  const controller = async (silent) => {
    const [{ connect }, { controllerWallet, disconnectController }] = await Promise.all([import("./wallet.js"), import("./cartridge.js")]);
    const signer = await connect(controllerWallet(net), net.chain_id, { silent });
    signer.disconnect = disconnectController;
    store.set("controller");
    use(signer);
  };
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
        h("button", { type: "button", class: "lnk", onclick: () => {
          if (s.disconnect) s.disconnect().catch(() => {});
          store.set(null);
          shim.setSigner(null);
          render();
        } }, "Disconnect"),
        receiving(env, s),
      );
      return;
    }
    const menu = h("div", { class: "wallets" });
    const btn = h("button", { type: "button", class: "btn primary sm" }, "Connect wallet");
    btn.addEventListener("click", async () => {
      menu.replaceChildren();
      const { wallets, connect } = await import("./wallet.js");
      // Controller registers itself with the wallet standard once loaded;
      // it has its own button below.
      const ws = wallets().filter((w) => w.name !== "Controller");
      for (const w of ws) {
        menu.append(h("button", { type: "button", class: "wbtn", onclick: async () => {
          try {
            use(await connect(w, net.chain_id));
          } catch (e) {
            menu.append(h("p", { class: "note err" }, `Not connected: ${e.message || e}`));
          }
        } }, w.icon ? h("img", { src: w.icon, alt: "", width: "20", height: "20" }) : null, w.name));
      }
      const cbtn = h("button", { type: "button", class: "wbtn cartridge", title: "Passkey Starknet account in a window from x.cartridge.gg. No browser extension." }, "Cartridge Controller");
      cbtn.addEventListener("click", async () => {
        cbtn.disabled = true;
        cbtn.textContent = "Cartridge Controller: loading...";
        try {
          await controller(false);
        } catch (e) {
          cbtn.disabled = false;
          cbtn.textContent = "Cartridge Controller";
          menu.append(h("p", { class: "note err" }, `Not connected: ${e.message || e}`));
        }
      });
      menu.append(cbtn);
      if (!ws.length) menu.append(h("p", { class: "faint sm" }, "No Starknet wallet extension found in this browser. Use Cartridge Controller (passkey, no extension), or install Ready or Braavos and reload."));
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
  if (store.get() === "controller") controller(true).catch(() => store.set(null));
  return bar;
}

// HdRegistry `register_account` (SPEC "Value", "Recipients"): a contract can
// pay native value to an account only if it is the transaction's sender or
// has registered its EVM address once. `account_of(low160) == account` means
// it has. Registries deployed before the entry point existed answer with an
// error; the control then stays hidden.
const SEL_ACCOUNT_OF = "0x03a8811430aebb75d552578aa4b5de4d0be0630bc4d3f4d82ea3fd41242de6f9";
function receiving(env, s) {
  const { shim, net } = env;
  const slot = h("span", { class: "sm" });
  if (!net.registry) return slot;
  const low = BigInt(s.address) & ((1n << 160n) - 1n);
  const mask = (1n << 128n) - 1n;
  shim.starkCall(net.registry, SEL_ACCOUNT_OF, [low & mask, low >> 128n]).then((r) => {
    if (BigInt(r[0]) === BigInt(s.address)) {
      slot.replaceChildren(h("span", { class: "faint", title: "Contracts can pay this account native STRK, whoever sends the transaction." }, "receiving enabled"));
      return;
    }
    const b = h("button", { type: "button", class: "lnk", title: "One transaction: HdRegistry.register_account(). Lets contracts (a marketplace paying a seller, a lending market paying a receiver) send native STRK to this account when someone else sends the transaction." }, "Enable receiving from contracts");
    b.addEventListener("click", async () => {
      b.disabled = true;
      b.textContent = "confirm in your wallet...";
      try {
        const hash = await s.execute([{ contract_address: F.hex64(net.registry), entry_point: "register_account", calldata: [] }]);
        b.textContent = "sent, waiting...";
        await env.rpc.call("starknet_getTransactionReceipt", [F.hex64(BigInt(hash))]).catch(() => null);
        for (let i = 0; i < 60; i++) {
          const r2 = await shim.starkCall(net.registry, SEL_ACCOUNT_OF, [low & mask, low >> 128n]);
          if (BigInt(r2[0]) === BigInt(s.address)) {
            slot.replaceChildren(h("span", { class: "faint" }, "receiving enabled"));
            return;
          }
          await new Promise((res) => setTimeout(res, 3000));
        }
        b.disabled = false;
        b.textContent = "Enable receiving from contracts (not confirmed yet; retry)";
      } catch (e) {
        b.disabled = false;
        b.textContent = `Enable receiving from contracts (${e.message || e})`;
      }
    });
    slot.replaceChildren(b);
  }).catch(() => {});
  return slot;
}

main();
