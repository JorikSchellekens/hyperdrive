// hyperdrive registry: the /apps/ pages. Each app is ordinary ethers v6 code
// over the EIP-1193 provider in eip1193.js, which turns EVM JSON-RPC into
// Starknet calls of the hyperdrive contracts and invokes through a Starknet
// wallet. This entry is small: it reads the page's config, sets up the
// provider, the wallet control of the app header and the page's one faucet
// card, then loads the app (and ethers) lazily.

import { Rpc } from "./rpc.js";
import { StarknetEip1193, announce } from "./eip1193.js";
import { checksum, keccak } from "./abi.js";
import * as F from "./felt.js";
import { h, copyBtn, short } from "./ui.js";
import { icon, setWalletOpener, autoHelp } from "./apps/ds.js";

const APPS = {
  token: () => import("./apps/token.js"),
  vault: () => import("./apps/vault.js"),
  morpho: () => import("./apps/morpho.js"),
  uniswap: () => import("./apps/uniswap.js"),
  governance: () => import("./apps/governance.js"),
  ens: () => import("./apps/ens.js"),
  seaport: () => import("./apps/seaport.js"),
  eas: () => import("./apps/eas.js"),
};

async function main() {
  const idx = document.getElementById("hd-apps-index");
  if (idx) return indexCounts(JSON.parse(idx.textContent));
  const band = document.getElementById("hd-gov-band");
  if (band) return govBand(JSON.parse(band.textContent));
  const dir = document.getElementById("hd-protocols");
  if (dir) return protocols(JSON.parse(dir.textContent));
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
  // "Connect wallet" links (the onboarding steps) open the menu: ?connect.
  if (bar && new URLSearchParams(location.search).has("connect")) setTimeout(() => env.openWallet && env.openWallet(), 0);
  // The faucet is one card under the header (faucet.js faucetBar); the
  // apps' own faucetPanel() calls then only register their refresh hooks.
  const fslot = document.getElementById("app-faucet");
  const faucet = fslot && (cfg.faucets || []).some((f) => f.evm)
    ? (env.shellFaucet = true, import("./apps/faucet.js").then((m) => m.faucetBar(env, fslot)).catch((e) => console.warn("faucet", e)))
    : null;
  const box = document.getElementById("app-main");
  const load = APPS[cfg.app];
  if (!box || !load) return;
  // Protocol terms in labels get a "?" with their glossary definition.
  autoHelp(box);
  try {
    const mod = await load();
    await mod.mount(box, env);
  } catch (e) {
    box.replaceChildren(h("p", { class: "note err" }, `The app could not start: ${e.message || e}`));
    throw e;
  } finally {
    await faucet;
  }
}

// /apps/: each card's live number (pools, markets, names, sales,
// proposals) from the count of one event in the contract's logs since its
// deploy block. A count of 0 or a failed read leaves the card's static line.
async function indexCounts(cfg) {
  const net = cfg.network;
  if (!net || !net.rpc || !net.rpc.length) return;
  const shim = new StarknetEip1193({ rpc: new Rpc(net.rpc), registry: net.registry, chainId: net.chain_id, valueToken: net.value_token });
  await Promise.all((cfg.counts || []).map(async (c) => {
    const el = document.querySelector(`[data-count="${c.id}"] .ac-v`);
    if (!el) return;
    try {
      const topic = "0x" + [...keccak(c.sig)].map((b) => b.toString(16).padStart(2, "0")).join("");
      const logs = await shim.request({ method: "eth_getLogs", params: [{ address: c.evm, fromBlock: "0x" + Number(c.from || 0).toString(16), toBlock: "latest", topics: [topic] }] });
      const n = logs.length;
      if (n > 0) el.replaceChildren(h("b", null, n.toLocaleString("en-US")), ` ${n === 1 ? c.one : c.many}`);
    } catch (e) { /* the static line stays */ }
  }));
}

// The home page's governance band: vSTRK supply, quorum, proposals and the
// contracts the timelock owns, read live (apps/govstats.js). A number that
// is 0 or could not be read stays hidden.
async function govBand(cfg) {
  const net = cfg.network;
  if (!net || !net.rpc || !net.rpc.length) return;
  const shim = new StarknetEip1193({ rpc: new Rpc(net.rpc), registry: net.registry, chainId: net.chain_id, valueToken: net.value_token });
  const { govNumbers, fillNumbers, fillFlow } = await import("./apps/govstats.js");
  const n = await govNumbers(shim, cfg);
  fillNumbers(document.getElementById("gov-numbers"), n);
  fillFlow(document.querySelector(".pflow"), n);
}

// /protocols/: each contract's owner() and the proposals that target a
// protocol's contracts, read live (apps/protocols.js).
async function protocols(cfg) {
  const net = cfg.network;
  if (!net || !net.rpc || !net.rpc.length) return;
  const shim = new StarknetEip1193({ rpc: new Rpc(net.rpc), registry: net.registry, chainId: net.chain_id, valueToken: net.value_token });
  const { mountDirectory } = await import("./apps/protocols.js");
  await mountDirectory(cfg, shim);
}

// localStorage key: "controller" while a Cartridge Controller account is
// connected, so a reload reconnects it without opening its window.
const LAST = "hd-wallet";
const store = {
  get: () => { try { return localStorage.getItem(LAST); } catch (e) { return null; } },
  set: (v) => { try { v ? localStorage.setItem(LAST, v) : localStorage.removeItem(LAST); } catch (e) { /* storage off */ } },
};

// The wallet control of the app header. Disconnected: "Connect wallet",
// which opens a menu of the wallets found (get-starknet), Cartridge
// Controller and, on dev networks, the devnet signer. Connected: one chip
// with the wallet name and Starknet address; it opens a popover with the
// EVM address the contracts see (msg.sender) and the receiving status.
function walletBar(env) {
  const { shim, net } = env;
  const bar = h("div", { class: "wbar" });
  const pop = h("div", { class: "wpop", hidden: true });
  let toggle = null;
  const close = () => { pop.hidden = true; if (toggle) toggle.setAttribute("aria-expanded", "false"); };
  const open = () => { pop.hidden = false; if (toggle) toggle.setAttribute("aria-expanded", "true"); };
  document.addEventListener("click", (e) => { if (!bar.contains(e.target) && !e.target.closest?.("[data-open-wallet]")) close(); });
  document.addEventListener("keydown", (e) => { if (e.key === "Escape") close(); });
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
    close();
    if (s) {
      const wrong = s.chainId && net.chain_id && BigInt(s.chainId) !== BigInt(net.chain_id);
      const sn = F.hex64(s.address);
      const evm = checksum(BigInt(s.address) & ((1n << 160n) - 1n));
      toggle = h("button", { type: "button", class: "wchip", "aria-haspopup": "true", "aria-expanded": "false", title: sn },
        h("span", { class: "dot ok", "aria-hidden": "true" }), h("span", { class: "wname" }, s.name), " ", h("span", { class: "mono" }, short(sn)), icon("chevron"));
      toggle.addEventListener("click", () => (pop.hidden ? open() : close()));
      const slot = receiving(env, s);
      pop.replaceChildren(
        h("div", { class: "wrow" }, h("div", { class: "wk" }, `${s.name} account on ${net.name}`),
          h("div", { class: "wv" }, h("span", { class: "mono", title: sn }, short(sn)), copyBtn(sn, "Starknet account address"))),
        h("div", { class: "wrow" }, h("div", { class: "wk" }, "EVM address used by the contracts"),
          h("div", { class: "wv" }, h("span", { class: "mono", title: evm }, short(evm)), copyBtn(evm, "EVM address")),
          h("p", { class: "wx" }, "msg.sender in the contracts: the low 160 bits of your Starknet address. Your tokens and positions are held at it.")),
        slot.inPopover,
        // Phones hide the header's close button: disconnect from here.
        h("div", { class: "wrow wdisc" }, h("button", { type: "button", class: "btn sm", onclick: () => disconnect() }, "Disconnect")),
      );
      const disconnect = () => {
        if (s.disconnect) s.disconnect().catch(() => {});
        store.set(null);
        shim.setSigner(null);
        render();
      };
      bar.replaceChildren(
        ...(wrong ? [h("span", { class: "vbad sm wwrong" }, `Switch the wallet to ${net.name}`)] : []),
        slot.inBar,
        h("div", { class: "wanchor" }, toggle, pop),
        h("button", { type: "button", class: "icon-btn wout", title: "Disconnect", onclick: () => disconnect() }, icon("close"), h("span", { class: "sr" }, "Disconnect")),
      );
      return;
    }
    const menu = h("div", { class: "wallets" });
    toggle = h("button", { type: "button", class: "btn primary sm", "aria-haspopup": "true", "aria-expanded": "false" }, "Connect wallet");
    toggle.addEventListener("click", async () => {
      if (!pop.hidden) return close();
      menu.replaceChildren();
      open();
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
      menu.append(cbtn, h("p", { class: "faint sm" }, ws.length
        ? "Cartridge Controller signs with a passkey and needs no extension."
        : "No Starknet wallet extension found. Cartridge Controller signs with a passkey and needs no extension; or install Ready or Braavos and reload."));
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
    pop.replaceChildren(h("p", { class: "wk" }, `Connect a Starknet wallet on ${net.name}. Reads need no wallet.`), menu);
    bar.replaceChildren(h("div", { class: "wanchor" }, toggle, pop));
  };
  // Other parts of the page (the faucet's "Connect wallet to claim") open the menu.
  // It opens after the current click has finished bubbling: that click
  // lands outside the bar and would otherwise close the menu again.
  env.openWallet = () => {
    if (shim.signer || !toggle) return;
    bar.scrollIntoView({ block: "nearest" });
    setTimeout(() => { if (pop.hidden && toggle) toggle.click(); }, 0);
  };
  setWalletOpener(env.openWallet);
  shim.requestSigner = null;
  render();
  if (store.get() === "controller") controller(true).catch(() => store.set(null));
  return bar;
}

// HdRegistry `register_account` (SPEC "Value", "Recipients"): a contract can
// pay native value to an account only if it is the transaction's sender or
// has registered its EVM address once. `account_of(low160) == account` means
// it has. Registries deployed before the entry point existed answer with an
// error; the control then stays hidden. Returns two slots: `inBar` (the
// "Enable" link while it is needed, then the confirmation) and `inPopover`
// (the status when it was already enabled).
const SEL_ACCOUNT_OF = "0x03a8811430aebb75d552578aa4b5de4d0be0630bc4d3f4d82ea3fd41242de6f9";
function receiving(env, s) {
  const { shim, net } = env;
  const inBar = h("span", { class: "wrecv sm" });
  const inPopover = h("div", { class: "wrow wrecvp", hidden: true });
  if (!net.registry) return { inBar, inPopover };
  const low = BigInt(s.address) & ((1n << 160n) - 1n);
  const mask = (1n << 128n) - 1n;
  const enabled = (where) => where.replaceChildren(icon("check", "ok"),
    h("span", { title: "Contracts can pay this account native STRK, whoever sends the transaction." }, "Receiving enabled"));
  shim.starkCall(net.registry, SEL_ACCOUNT_OF, [low & mask, low >> 128n]).then((r) => {
    if (BigInt(r[0]) === BigInt(s.address)) {
      inPopover.hidden = false;
      enabled(inPopover);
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
            enabled(inBar);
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
    inBar.replaceChildren(b);
  }).catch(() => {});
  return { inBar, inPopover };
}

main();
