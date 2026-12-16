// /port/: paste an Etherscan link or Ethereum address -> check -> compile ->
// declare and deploy straight from a Starknet wallet (Ready / Braavos).

import { Rpc } from "./rpc.js";
import { P, hex, hex64, encodeBytes, snSelector } from "./felt.js";
import { h } from "./ui.js";

const shortAddr = (a) => (a && a.length > 14 ? `${a.slice(0, 6)}...${a.slice(-4)}` : a || "");

const UDC = "0x02ceed65a4bd731034c01113685c831b01c15d7d432f71afb1cf1634b53a2125";
const EXAMPLES = [
  { label: "PEPE", addr: "0x6982508145454Ce325dDbE47a25d4ec3d2311933" },
  { label: "WETH9", addr: "0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2" },
  { label: "Permit2", addr: "0x000000000022D473030F116dDEE9F6B43aC78BA3" },
  { label: "Multicall3", addr: "0xcA11bde05977b3631167028862bE2a173976CA11" },
];

const cfgEl = document.getElementById("hd-port");
if (cfgEl) {
  const cfg = JSON.parse(cfgEl.textContent);
  const net = cfg.network;
  const rpc = new Rpc(net.rpc);
  const root = document.getElementById("port-app");
  let signer = null;
  let checked = null;
  let built = null;
  let starkHash = null;
  let ethersMod = null;

  async function loadStarkHash() {
    if (!starkHash) starkHash = (await import("starknet")).hash;
    return starkHash;
  }
  async function loadEthers() {
    if (!ethersMod) ethersMod = await import("ethers");
    return ethersMod;
  }
  async function connectWallet() {
    const wmod = await import("./wallet.js");
    const list = wmod.wallets();
    if (!list.length) {
      throw new Error("No Starknet browser wallet found. Install Ready (Argent X) or Braavos to declare and deploy.");
    }
    signer = await wmod.connect(list[0], net.chain_id);
    renderWallet();
    return signer;
  }

  async function isDeclared(classHash) {
    try {
      await rpc.call("starknet_getClass", ["latest", classHash]);
      return true;
    } catch {
      return false;
    }
  }

  async function waitTx(txHash, onStatus) {
    for (let i = 0; i < 90; i++) {
      try {
        const r = await rpc.call("starknet_getTransactionReceipt", [txHash]);
        if (r && (r.execution_status === "SUCCEEDED" || r.finality_status === "ACCEPTED_ON_L2" || r.finality_status === "ACCEPTED_ON_L1")) {
          if (r.execution_status === "REVERTED") throw new Error(r.revert_reason || "Transaction reverted");
          return r;
        }
        if (r && r.execution_status === "REVERTED") throw new Error(r.revert_reason || "Transaction reverted");
      } catch (e) {
        if (e.message && /reverted/i.test(e.message)) throw e;
      }
      if (onStatus) onStatus(`Waiting for confirmation (${i * 2}s)...`);
      await new Promise((r) => setTimeout(r, 2000));
    }
    throw new Error("Timed out waiting for transaction receipt; check Voyager.");
  }

  function randomSalt() {
    const b = new Uint8Array(31);
    crypto.getRandomValues(b);
    let v = 0n;
    for (const x of b) v = (v << 8n) | BigInt(x);
    return hex(v);
  }

  function parseArg(val, type) {
    const s = String(val ?? "").trim();
    if (type === "bool") return s === "true" || s === "1";
    if (type.startsWith("uint") || type.startsWith("int")) return BigInt(s || "0");
    if (type.endsWith("[]")) return JSON.parse(s || "[]");
    return s;
  }

  function hexToBytes(hstr) {
    const clean = (hstr || "0x").replace(/^0x/, "");
    const out = new Uint8Array(clean.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    return out;
  }

  // UI containers
  const walletSlot = h("div", { class: "port-wallet" });
  const inputEl = h("input", {
    type: "text",
    id: "port-input",
    placeholder: "https://etherscan.io/address/0x... or 0x...",
    spellcheck: "false",
    autocomplete: "off",
  });
  const chainSel = h("select", { id: "port-chain", "aria-label": "Source chain" },
    h("option", { value: "1" }, "Ethereum"),
    h("option", { value: "11155111" }, "Ethereum Sepolia"),
    h("option", { value: "8453" }, "Base"),
    h("option", { value: "42161" }, "Arbitrum"),
    h("option", { value: "10" }, "Optimism"),
  );
  const checkBtn = h("button", { type: "submit", class: "btn primary" }, "Check on Starknet");
  const statusEl = h("div", { class: "port-status", "aria-live": "polite" });
  const checkSlot = h("div", { class: "port-stage" });
  const buildSlot = h("div", { class: "port-stage" });
  const deploySlot = h("div", { class: "port-stage" });

  function renderWallet() {
    walletSlot.replaceChildren();
    if (signer) {
      walletSlot.append(
        h("span", { class: "port-wchip" }, `${signer.name}: ${shortAddr(signer.address)}`),
      );
    } else {
      const btn = h("button", { type: "button", class: "btn" }, "Connect Starknet wallet");
      btn.addEventListener("click", () => connectWallet().catch((e) => setStatus(e.message, "err")));
      walletSlot.append(btn);
    }
  }

  function setStatus(msg, kind = "") {
    statusEl.className = "port-status" + (kind ? ` ${kind}` : "");
    statusEl.textContent = msg || "";
  }

  const form = h("form", { class: "port-form" },
    h("label", { class: "sr", for: "port-input" }, "Ethereum contract address or Etherscan URL"),
    inputEl,
    chainSel,
    checkBtn,
  );
  const exRow = h("div", { class: "port-ex" },
    h("span", { class: "faint sm" }, "Try an example: "),
    ...EXAMPLES.map((ex) => {
      const b = h("button", { type: "button", class: "chip" }, ex.label);
      b.addEventListener("click", () => {
        inputEl.value = ex.addr;
        chainSel.value = "1";
        runCheck();
      });
      return b;
    }),
  );

  root.replaceChildren(
    h("div", { class: "port-top" }, form, walletSlot),
    exRow,
    statusEl,
    checkSlot,
    buildSlot,
    deploySlot,
  );
  renderWallet();

  form.addEventListener("submit", (ev) => {
    ev.preventDefault();
    runCheck();
  });

  async function runCheck() {
    const raw = inputEl.value.trim();
    if (!raw) return;
    checkBtn.disabled = true;
    checked = null;
    built = null;
    checkSlot.replaceChildren();
    buildSlot.replaceChildren();
    deploySlot.replaceChildren();
    setStatus("Fetching verified Solidity from Sourcify and running hyperdrive check...");
    try {
      const resp = await fetch("/api/check", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ input: raw, chain_id: Number(chainSel.value) }),
      });
      const data = await resp.json();
      if (!resp.ok) throw new Error(data.error || `HTTP ${resp.status}`);
      checked = data;
      const u = new URL(location.href);
      u.searchParams.set("addr", data.address);
      history.replaceState(null, "", u);
      setStatus("");
      renderCheck();
    } catch (e) {
      setStatus(e.message || String(e), "err");
    } finally {
      checkBtn.disabled = false;
    }
  }

  function renderCheck() {
    if (!checked) return;
    const d = checked;
    const findings = d.findings || [];
    const divCodes = [...new Set(findings.filter((f) => f.tier === "divergent").map((f) => f.code))];
    const blocked = findings.filter((f) => f.tier === "blocked");
    const tiers = d.tiers || {};
    const exactN = tiers.exact ?? 0;
    const mappedN = tiers.mapped ?? findings.filter((f) => f.tier === "mapped").length;
    const divN = tiers.divergent ?? findings.filter((f) => f.tier === "divergent").length;
    const blkN = tiers.blocked ?? blocked.length;

    const proxyNote = d.is_proxy && d.implementations && d.implementations.length
      ? h("div", { class: "callout info" },
          h("strong", {}, "Proxy contract detected. "),
          `Implementation: ${d.implementations[0]} `,
          (() => {
            const b = h("button", { type: "button", class: "btn sm", style: "margin-left:8px" }, "Check implementation instead");
            b.addEventListener("click", () => {
              inputEl.value = d.implementations[0];
              runCheck();
            });
            return b;
          })(),
        )
      : null;

    const tiles = h("div", { class: "tiers" },
      ...[["exact", exactN, "proved equivalent"], ["mapped", mappedN, "mapped under assumption"],
          ["divergent", divN, "behaves differently"], ["blocked", blkN, "blocks build"]].map(([t, n, txt]) =>
        h("div", {}, h("span", { class: `badge ${t}` }, t), h("b", {}, String(n)), h("p", {}, txt))
      ),
    );

    const list = [];
    for (const f of [...blocked, ...findings.filter((x) => x.tier === "divergent")]) {
      list.push(h("div", { class: "finding" },
        h("div", { class: "fh" },
          h("a", { class: "code", href: `/how-it-works/#${f.code}` }, f.code || ""),
          h("span", { class: `badge ${f.tier}` }, f.tier),
          h("span", { class: "title" }, f.title || f.message || ""),
          h("span", { class: "loc" }, f.file ? `${f.file}${f.line ? ":" + f.line : ""}` : ""),
        ),
        f.snippet ? h("pre", {}, h("code", {}, f.snippet)) : null,
      ));
    }

    const ackBox = divCodes.length
      ? h("label", { class: "port-ack" },
          h("input", { type: "checkbox", id: "port-ack-cb", checked: "true" }),
          ` Acknowledge ${divCodes.length} divergent code${divCodes.length === 1 ? "" : "s"} (${divCodes.join(", ")}) for this build`,
        )
      : null;

    const buildBtn = h("button", { type: "button", class: "btn primary" }, "Compile for Starknet");
    if (blkN > 0) buildBtn.disabled = true;
    buildBtn.addEventListener("click", () => {
      const cb = document.getElementById("port-ack-cb");
      const ack = cb && cb.checked ? divCodes : [];
      runBuild(ack, buildBtn);
    });

    checkSlot.replaceChildren(
      h("section", { class: "port-card" },
        h("div", { class: "port-ch" },
          h("div", {},
            h("p", { class: "kicker" }, `Step 1 · Sourcify ${d.sourcify_match} match · solc ${d.solc}`),
            h("h2", {}, d.name),
            h("p", { class: "faint sm mono" }, d.address, " · ",
              h("a", { href: d.source_url, target: "_blank", rel: "noopener" }, "Sourcify source")),
          ),
          buildBtn,
        ),
        proxyNote,
        tiles,
        ...list,
        ackBox,
        blkN > 0 ? h("p", { class: "callout fail" },
          h("strong", {}, "Cannot build unmodified. "),
          "This contract has blocked findings (such as unlinked hard-coded addresses or unsupported opcodes). Use the hyperdrive CLI locally to configure [links] or edit the source.") : null,
      ),
    );
  }

  async function runBuild(ack, btn) {
    btn.disabled = true;
    buildSlot.replaceChildren();
    deploySlot.replaceChildren();
    setStatus("Compiling Solidity -> Yul -> Cairo -> Sierra / CASM (15 to 90s on a fresh contract)...");
    try {
      const resp = await fetch("/api/build", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ address: checked.address, chain_id: checked.chain_id, acknowledge: ack }),
      });
      const data = await resp.json();
      if (!resp.ok) throw new Error(data.error || `HTTP ${resp.status}`);
      setStatus("Computing Starknet class hashes and checking Sepolia declaration status...");
      const sh = await loadStarkHash();
      for (const c of data.classes) {
        const [sierraRes, casmRes] = await Promise.all([fetch(c.sierra_url), fetch(c.casm_url)]);
        c.sierra = await sierraRes.json();
        c.casm = await casmRes.json();
        c.class_hash = hex64(sh.computeSierraContractClassHash(c.sierra));
        c.compiled_class_hash = hex64(sh.computeCompiledClassHashBlake(c.casm));
        c.declared = await isDeclared(c.class_hash);
      }
      built = data;
      setStatus("");
      renderBuildAndDeploy();
    } catch (e) {
      setStatus(e.message || String(e), "err");
    } finally {
      btn.disabled = false;
    }
  }

  function renderBuildAndDeploy() {
    if (!built) return;
    const d = built;
    const rows = d.classes.map((c) => {
      const st = c.declared
        ? h("span", { class: "badge deployed" }, "declared on Sepolia")
        : h("span", { class: "badge builds" }, "needs declare");
      return h("tr", {},
        h("td", { class: "mono pri" }, c.name + (c.is_main ? " (main)" : " (part)")),
        h("td", { class: "mono" }, shortAddr(c.class_hash)),
        h("td", { class: "num" }, `${c.casm_felts.toLocaleString()} / 81,920`),
        h("td", {}, st),
      );
    });

    buildSlot.replaceChildren(
      h("section", { class: "port-card" },
        h("p", { class: "kicker" }, `Step 2 · Compiled in ${d.cached ? "0.1s (cached)" : d.build_seconds + "s"}`),
        h("h2", {}, `${d.classes.length} Starknet class${d.classes.length === 1 ? "" : "es"} ready`),
        h("div", { class: "table rtable" },
          h("table", {},
            h("thead", {}, h("tr", {},
              h("th", {}, "Class"), h("th", {}, "Class hash"), h("th", { class: "num" }, "CASM felts"), h("th", {}, "Status"),
            )),
            h("tbody", {}, ...rows),
          ),
        ),
        d.assumptions_md
          ? h("details", { class: "tcollapse", style: "margin-top:16px" },
              h("summary", {}, "ASSUMPTIONS.md"),
              h("pre", {}, h("code", {}, d.assumptions_md)))
          : null,
      ),
    );

    renderDeploy();
  }

  function renderDeploy() {
    if (!built) return;
    const d = built;
    const undeclared = d.classes.filter((c) => !c.declared);
    const ctorInputs = d.constructor || [];
    const fieldEls = [];
    const ctorForm = ctorInputs.length
      ? h("div", { class: "port-ctor" },
          h("h3", {}, "Constructor arguments"),
          ...ctorInputs.map((inp, idx) => {
            const el = h("input", {
              type: "text",
              placeholder: inp.type === "address" ? "0x... (EVM address)" : inp.type,
              id: `ctor-${idx}`,
            });
            fieldEls.push({ inp, el });
            return h("label", { class: "port-field" },
              h("span", {}, `${inp.name || "arg" + idx} `, h("code", {}, inp.type)),
              el,
            );
          }),
        )
      : h("p", { class: "muted sm" }, "No constructor arguments.");

    const actionLog = h("div", { class: "port-log" });
    const btns = [];

    if (undeclared.length) {
      const next = undeclared[0];
      const decBtn = h("button", { type: "button", class: "btn primary" },
        `Declare ${next.name} (${undeclared.length} left)`);
      decBtn.addEventListener("click", async () => {
        decBtn.disabled = true;
        try {
          if (!signer) await connectWallet();
          actionLog.textContent = `Open ${signer.name} to approve declaring ${next.name}...`;
          const sierraPayload = {
            ...next.sierra,
            abi: typeof next.sierra.abi === "string" ? next.sierra.abi : JSON.stringify(next.sierra.abi || []),
          };
          const tx = await signer.declare(sierraPayload, next.compiled_class_hash);
          actionLog.replaceChildren(
            `Declare tx sent: `,
            h("a", { href: `${net.explorer}/tx/${tx}`, target: "_blank", rel: "noopener", class: "mono" }, shortAddr(tx)),
            " (waiting for confirmation...)",
          );
          await waitTx(tx, (m) => { actionLog.textContent = m; });
          next.declared = true;
          renderBuildAndDeploy();
        } catch (e) {
          actionLog.textContent = e.message || String(e);
          decBtn.disabled = false;
        }
      });
      btns.push(decBtn);
    } else {
      const depBtn = h("button", { type: "button", class: "btn primary" }, `Deploy ${d.name} to ${net.name}`);
      depBtn.addEventListener("click", async () => {
        depBtn.disabled = true;
        try {
          if (!signer) await connectWallet();
          const [{ AbiCoder }, sh] = await Promise.all([loadEthers(), loadStarkHash()]);
          let ctorBytes = new Uint8Array(0);
          if (fieldEls.length) {
            const types = fieldEls.map((f) => f.inp.type);
            const vals = fieldEls.map((f) => parseArg(f.el.value, f.inp.type));
            const encoded = AbiCoder.defaultAbiCoder().encode(types, vals);
            ctorBytes = hexToBytes(encoded);
          }
          const mainCls = d.classes.find((c) => c.is_main) || d.classes[d.classes.length - 1];
          const ctorCalldata = [hex(P - 1n), net.registry, ...encodeBytes(ctorBytes).map(hex)];
          const salt = randomSalt();
          const predicted = hex64(sh.calculateContractAddressFromHash(salt, mainCls.class_hash, ctorCalldata, 0n));
          const udcCalldata = [mainCls.class_hash, salt, "0x0", hex(ctorCalldata.length), ...ctorCalldata];

          actionLog.textContent = `Open ${signer.name} to approve deploying ${d.name}...`;
          const tx = await signer.execute([{
            contract_address: UDC,
            entry_point: "deployContract",
            calldata: udcCalldata,
          }]);
          actionLog.replaceChildren(
            `Deploy tx sent: `,
            h("a", { href: `${net.explorer}/tx/${tx}`, target: "_blank", rel: "noopener", class: "mono" }, shortAddr(tx)),
            " (waiting for confirmation...)",
          );
          await waitTx(tx, (m) => { actionLog.textContent = m; });

          let aliasHex = "";
          try {
            const al = await rpc.call("starknet_call", [{
              contract_address: predicted,
              entry_point_selector: snSelector("__hd_alias"),
              calldata: [],
            }, "latest"]);
            if (al && al.length >= 2) {
              const v = BigInt(al[0]) + (BigInt(al[1]) << 128n);
              aliasHex = "0x" + v.toString(16).padStart(40, "0");
            }
          } catch {}

          const verifyCmd = `hyperdrive verify ${d.address} --starknet ${predicted} --network sepolia`;
          actionLog.replaceChildren(
            h("div", { class: "callout info" },
              h("strong", {}, `${d.name} is live on ${net.name}. `),
              h("div", { class: "mono sm", style: "margin-top:6px" },
                "Starknet address: ",
                h("a", { href: `${net.explorer}/contract/${predicted}`, target: "_blank", rel: "noopener" }, predicted),
              ),
              aliasHex ? h("div", { class: "mono sm" }, `EVM alias: ${aliasHex}`) : null,
              h("div", { style: "margin-top:8px" }, "Verify independently: ", h("code", {}, verifyCmd)),
            ),
          );
        } catch (e) {
          actionLog.textContent = e.message || String(e);
          depBtn.disabled = false;
        }
      });
      btns.push(depBtn);
    }

    deploySlot.replaceChildren(
      h("section", { class: "port-card" },
        h("p", { class: "kicker" }, `Step 3 · Deploy to ${net.name}`),
        h("h2", {}, undeclared.length ? "Declare classes, then deploy" : `Deploy ${d.name}`),
        undeclared.length
          ? h("p", { class: "muted sm" }, "Declaring a new Starknet class requires Ready (Argent X) or Braavos and Sepolia STRK for the declare fee.")
          : h("p", { class: "muted sm" }, "All classes are already declared on Sepolia. One UDC transaction deploys your instance and registers its EVM alias."),
        ctorForm,
        h("div", { class: "actions", style: "margin-top:16px" }, ...btns),
        actionLog,
      ),
    );
  }

  const initAddr = new URLSearchParams(location.search).get("addr");
  if (initAddr) {
    inputEl.value = initAddr;
    runCheck();
  }
}
