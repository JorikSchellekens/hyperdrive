// Shared pieces of the /apps/ pages: ethers over the EIP-1193 provider,
// address and amount inputs, a transaction runner with status, numbers.
// The design system components (tiles, emptyState, skeleton, toast, icon,
// tokenIcon, netPill) live in ds.js and are re-exported here: see the API
// comment at the top of ds.js.

import { AbiCoder, BrowserProvider, Contract, Interface, getAddress, id, isError, toBeHex, toUtf8String } from "ethers";
import { h, copyBtn, short, group } from "../ui.js";
import * as F from "../felt.js";

import { tiles, emptyState, skeleton, toast, icon, tokenIcon, netPill, connectButton, openWallet, dataTable, stackTable,
  help, term, labelHelp, confirmDialog, disabledWhy, TERMS } from "./ds.js";

export { h, copyBtn, short, group };
export { tiles, emptyState, skeleton, toast, icon, tokenIcon, netPill, connectButton, openWallet, dataTable, stackTable,
  help, term, labelHelp, confirmDialog, disabledWhy, TERMS };

/// The Starknet Sepolia STRK faucet (build.py STRK_FAUCET).
export const STRK_FAUCET = "https://faucet.starknet.io/";

// HdRegistry.account_of(low160) -> the account that registered that EVM
// address with register_account ("Enable receiving from contracts"), or 0.
const SEL_ACCOUNT_OF = "0x03a8811430aebb75d552578aa4b5de4d0be0630bc4d3f4d82ea3fd41242de6f9";
const M160 = (1n << 160n) - 1n;

/// Can a contract pay `evm` native STRK when someone else sends the
/// transaction? Only when HdRegistry.account_of(evm) is an account whose low
/// 160 bits are `evm` (it used "Enable receiving from contracts"). true,
/// false, or null when the registry cannot tell (no account_of). Cached per
/// page; forgetReceiver(env, evm) drops the entry after a registration.
export function receivesNative(env, evm) {
  env.receivers ||= new Map();
  const key = String(evm).toLowerCase();
  if (!env.receivers.has(key)) {
    const low = BigInt(evm) & M160;
    const mask = (1n << 128n) - 1n;
    const p = env.net.registry
      ? env.shim.starkCall(env.net.registry, SEL_ACCOUNT_OF, [low & mask, low >> 128n]).then((r) => {
        const a = BigInt(r[0]);
        return a !== 0n && (a & M160) === low;
      }).catch(() => null)
      : Promise.resolve(null);
    env.receivers.set(key, p);
  }
  return env.receivers.get(key);
}
export function forgetReceiver(env, evm) {
  if (env.receivers) env.receivers.delete(String(evm).toLowerCase());
}

/// The Starknet call of "Enable receiving from contracts" (for runStarknet).
export function enableReceivingCall(env) {
  return { contract_address: F.hex64(env.net.registry), entry_point: "register_account", calldata: [], label: "HdRegistry.register_account()" };
}

export const MAX_UINT256 = (1n << 256n) - 1n;

export const ERC20_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function allowance(address owner, address spender) view returns (uint256)",
  "function transfer(address to, uint256 amount) returns (bool)",
  "function approve(address spender, uint256 amount) returns (bool)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "event Approval(address indexed owner, address indexed spender, uint256 value)",
];

/// ethers over the page's provider. The network is fixed: the chain id is the Starknet one.
export function ethersOf(env) {
  if (!env.provider) env.provider = new BrowserProvider(env.shim, BigInt(env.net.chain_id), { staticNetwork: true, pollingInterval: 4000 });
  return env.provider;
}

export async function signerOf(env) {
  if (!env.shim.signer) throw new Error("connect a Starknet wallet first");
  return ethersOf(env).getSigner();
}

export function account(env) {
  return env.shim.account();
}

/// An ERC20's metadata, cached per address: { address, symbol, name, decimals, contract }.
export async function tokenInfo(env, address) {
  env.tokens ||= new Map();
  const key = address.toLowerCase();
  if (!env.tokens.has(key)) {
    const c = new Contract(address, ERC20_ABI, ethersOf(env));
    env.tokens.set(key, (async () => {
      const [symbol, name, decimals] = await Promise.all([c.symbol().catch(() => null), c.name().catch(() => null), c.decimals().catch(() => 18n)]);
      return { address: getAddress(address), symbol: symbol || short(address), name, decimals: Number(decimals), contract: c };
    })());
    env.tokens.get(key).catch(() => env.tokens.delete(key));
  }
  return env.tokens.get(key);
}

// ---------------------------------------------------------------- numbers

/// v / 10^decimals as decimal text with digit groups, at most `max` fraction digits.
export function fmt(v, decimals, max = 6) {
  v = BigInt(v);
  const neg = v < 0n;
  if (neg) v = -v;
  const base = 10n ** BigInt(decimals);
  let int = v / base;
  let frac = (v % base).toString().padStart(decimals, "0");
  if (frac.length > max) {
    const cut = frac.slice(0, max);
    frac = cut;
  }
  frac = frac.replace(/0+$/, "");
  const text = group(int) + (frac ? "." + frac : "");
  return (neg ? "-" : "") + (text === "0" && v > 0n ? `<0.${"0".repeat(Math.max(0, max - 1))}1` : text);
}

/// Exact decimal text -> integer units; throws on bad input or too many decimals.
export function parseAmount(text, decimals) {
  const s = String(text).trim().replace(/[_,\s]/g, "");
  const m = s.match(/^(\d*)(?:\.(\d*))?$/);
  if (!m || (!m[1] && !m[2])) throw new Error("enter an amount like 1.5");
  const frac = m[2] || "";
  if (frac.length > decimals) throw new Error(`at most ${decimals} decimals`);
  return BigInt(m[1] || "0") * 10n ** BigInt(decimals) + BigInt(frac.padEnd(decimals, "0") || "0");
}

// ---------------------------------------------------------------- inputs

let uid = 0;

/// A labelled input. opts: { label, hint, placeholder, mono, value }.
export function input(opts) {
  const id = `ai${++uid}`;
  const el = h("input", { id, type: "text", class: opts.mono ? "mono" : null, placeholder: opts.placeholder || "", value: opts.value || null, autocomplete: "off", spellcheck: "false",
    inputmode: opts.inputmode || null, autocapitalize: opts.mono || opts.inputmode ? "off" : null });
  const note = h("div", { class: "note" });
  const wrap = h("div", { class: "fld" }, h("label", { for: id }, h("span", { class: "pn" }, opts.label), opts.hint ? h("span", { class: "ty" }, opts.hint) : null), el, note);
  return { wrap, el, note, get value() { return el.value; }, set value(v) { el.value = v; } };
}

export function select(label, options) {
  const id = `ai${++uid}`;
  const el = h("select", { id }, options.map(([v, t]) => h("option", { value: v }, t)));
  return { wrap: h("div", { class: "fld" }, h("label", { for: id }, h("span", { class: "pn" }, label)), el), el };
}

/// An address field: an EVM address (40 hex digits) or a Starknet address
/// (mapped to the address contracts see: its contract alias, else its low
/// 160 bits). get() resolves to a checksummed EVM address.
export function addressInput(env, label, hint = "EVM or Starknet address") {
  const f = input({ label, hint, placeholder: "0x...", mono: true });
  let timer;
  f.el.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(async () => {
      f.note.replaceChildren();
      f.el.removeAttribute("aria-invalid");
      const t = f.el.value.trim();
      if (!/^0x[0-9a-fA-F]{41,64}$/.test(t)) return;
      try {
        const a = await toEvm(env, t);
        f.note.replaceChildren(h("span", { class: "faint" }, "contracts see it as "), h("span", { class: "mono" }, a));
      } catch (e) { /* shown on submit */ }
    }, 300);
  });
  f.get = async () => {
    const t = f.el.value.trim();
    try {
      return await toEvm(env, t);
    } catch (e) {
      f.el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: ${e.message}`);
    }
  };
  return f;
}

export async function toEvm(env, text) {
  const t = text.trim();
  if (/^0x[0-9a-fA-F]{40}$/.test(t)) return getAddress(t.toLowerCase());
  if (/^0x[0-9a-fA-F]{1,64}$/.test(t) && BigInt(t) < F.P) {
    const a = await env.shim.aliasOf(BigInt(t));
    return getAddress("0x" + a.evm.toString(16).padStart(40, "0"));
  }
  throw new Error("enter a 0x address");
}

/// An amount field with an optional "Max" button. get() -> bigint units.
export function amountInput(label, decimalsOf, maxOf) {
  const f = input({ label, placeholder: "0.0", inputmode: "decimal" });
  if (maxOf) {
    const b = h("button", { type: "button", class: "lnk sm" }, "Max");
    b.addEventListener("click", async () => {
      const [m, d] = await Promise.all([maxOf(), decimalsOf()]);
      if (m !== null && m !== undefined) {
        f.el.value = fmtPlain(m, d);
        f.el.dispatchEvent(new Event("input"));
      }
    });
    f.wrap.querySelector("label").append(b);
  }
  f.get = async () => {
    try {
      return parseAmount(f.el.value, await decimalsOf());
    } catch (e) {
      f.el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: ${e.message}`);
    }
  };
  f.el.addEventListener("input", () => f.el.removeAttribute("aria-invalid"));
  return f;
}

/// Exact decimal text without digit groups (for inputs).
export function fmtPlain(v, decimals) {
  const base = 10n ** BigInt(decimals);
  const frac = (BigInt(v) % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return (BigInt(v) / base).toString() + (frac ? "." + frac : "");
}

// ---------------------------------------------------------------- layout

export function panel(title, ...kids) {
  return h("section", { class: "apanel" }, h("h2", null, title), ...kids);
}

/// An EVM address: the contract's name linked to its app or page when the
/// site knows it, the short address and a copy button. opts.explore: for an
/// address the site does not know, add a Voyager link once the registry
/// resolves it to a Starknet contract (oracles, rate models, proposal targets).
export function addrView(env, evm, label, opts = {}) {
  const a = getAddress(evm);
  const known = (env.cfg.known || {})[a.toLowerCase()];
  const el = h("span", { class: "xaddr" }, known ? h("a", { href: known.url || known.app || `/contracts/${known.slug}/` }, known.name, " ") : null,
    h("span", { class: "mono", title: a }, short(a)), copyBtn(a, label || "address"));
  if (!known && opts.explore && env.net.explorer && env.shim.resolve) {
    env.shim.resolve(a).then((r) => {
      if (r && r.sn) el.append(h("a", { class: "xv", href: `${env.net.explorer}/contract/${F.hex64(r.sn)}`, target: "_blank", rel: "noopener", "aria-label": `${label || "Contract"} on Voyager (opens in a new tab)` }, "Voyager", icon("external")));
    }).catch(() => {});
  }
  return el;
}

// ---------------------------------------------------------------- transactions

/// The text of an ethers error, with the decoded revert when there is one.
export function errText(e, iface) {
  if (e && (e.code === "ACTION_REJECTED" || e.code === 4001)) return "rejected in the wallet";
  if (e && e.data && typeof e.data === "string" && e.data.length >= 10) {
    // Error(string) and Panic(uint256) decode with any Interface.
    iface ||= [];
    try {
      const p = (iface instanceof Interface ? iface : new Interface(iface)).parseError(e.data);
      if (p) return `reverted: ${p.name}(${p.args.map(String).join(", ")})`;
    } catch (x) { /* fall through */ }
  }
  if (isError(e, "CALL_EXCEPTION")) return e.reason ? `reverted: ${e.reason}` : e.revert ? `reverted: ${e.revert.signature}` : e.shortMessage || "reverted";
  const m = (e && (e.shortMessage || (e.info && e.info.error && e.info.error.message) || e.message)) || String(e);
  return m.length > 300 ? m.slice(0, 300) + "..." : m;
}

/// The price oracles (registry/oracles: PragmaOracle for Morpho,
/// PragmaAggregatorV3 for ENS rent) revert StalePrice(uint128 pair, uint64
/// lastUpdated) when Pragma's median is more than an hour old. Pragma's
/// Sepolia publishers sometimes stop for hours; say so, with the age.
const STALE_SEL = id("StalePrice(uint128,uint64)").slice(0, 10);
function staleFeed(e, all) {
  const data = e && typeof e.data === "string" ? e.data : (all.match(/0x[0-9a-fA-F]{8,}/g) || []).find((d) => d.toLowerCase().startsWith(STALE_SEL)) || "";
  if (!data.toLowerCase().startsWith(STALE_SEL) && !/StalePrice/.test(all)) return null;
  let age = "";
  try {
    const [pair, updated] = AbiCoder.defaultAbiCoder().decode(["uint128", "uint64"], "0x" + data.slice(10));
    const h = (Date.now() / 1000 - Number(updated)) / 3600;
    const name = toUtf8String(toBeHex(pair)).replace(/\0/g, "");
    age = ` Pragma's ${name} price was last updated ${h >= 1 ? `${h.toFixed(1)} hours` : `${Math.round(h * 60)} minutes`} ago.`;
  } catch (x) { /* the age is optional */ }
  return `The price feed is stale, so this is paused until it updates.${age} The oracle accepts prices up to 1 hour old. Nothing was sent.`;
}

/// What went wrong, for a person: { text, fix } where fix is a link or a
/// button that resolves it, or null. Known cases: rejected in the wallet,
/// not enough STRK for the fee or the value, an account that is not
/// deployed yet, a wallet on another network, an RPC that did not answer.
/// Anything else keeps the decoded revert or the provider's message.
export function friendlyError(e, iface, opts = {}) {
  const raw = errText(e, iface);
  const all = `${raw} ${(e && e.message) || ""} ${(e && e.info && JSON.stringify(e.info).slice(0, 2000)) || ""}`;
  const faucet = (need) => h("a", { href: STRK_FAUCET, target: "_blank", rel: "noopener" }, need ? `Get ${need} Sepolia STRK from the faucet` : "Get Sepolia STRK from the faucet", h("span", { class: "sr" }, " (opens in a new tab)"));
  if (raw === "rejected in the wallet") return { text: "You declined it in the wallet. Nothing was sent.", fix: null };
  const stale = staleFeed(e, all);
  if (stale) return { text: stale, fix: null };
  if (/insufficient (max )?fee|insufficient (account )?balance|exceeds balance|balance is (too )?(low|small)|not enough (balance|funds)|max fee .*exceed|resources bounds|fee.*higher than|transfer amount exceeds/i.test(all)) {
    return { text: "Your account does not have enough STRK for this transaction (the amount plus the network fee).", fix: faucet(opts.need) };
  }
  if (/contract not found|is not deployed|account.*not.*deployed|undeployed|uninitialized/i.test(all)) {
    return { text: "Your Starknet account is not deployed yet. The wallet deploys it with your first transaction, which needs a little Sepolia STRK for the fee.", fix: faucet() };
  }
  if (/chain ?id|wrong network|network mismatch|switch.*network/i.test(all)) {
    return { text: "Your wallet is on another network. Switch it to Starknet Sepolia, then try again.", fix: null };
  }
  if (/failed to fetch|networkerror|network error|timed? ?out|timeout|429|503|502|ECONN|socket|rate limit/i.test(all)) {
    return { text: "The Starknet RPC did not answer. Nothing was sent; try again in a few seconds.",
      fix: opts.retry ? h("button", { type: "button", class: "lnk", onclick: opts.retry }, "Retry") : null };
  }
  return { text: raw, fix: null };
}

/// Run one transaction: `send()` returns an ethers TransactionResponse.
/// Shows the wallet wait, the Starknet tx hash, then the receipt status.
/// opts: { done, next } as in txRow: what changed and the next step.
export async function runTx(env, out, label, send, iface, opts = {}) {
  const t = txRow(out, label, opts);
  let tx;
  try {
    tx = await send();
  } catch (e) {
    return t.fail("Not sent", e, iface);
  }
  t.sent(env, tx.hash);
  try {
    return t.ok(await tx.wait());
  } catch (e) {
    const reason = e && e.receipt ? await revertReason(env, tx.hash) : null;
    return t.fail("Reverted", reason || e, iface);
  }
}

/// A row in the transaction list: the wallet wait, then the hash, then the
/// outcome. A toast follows the same states (with the seconds since it was
/// sent and a Voyager link), so the outcome shows wherever the user has
/// scrolled; the list (hidden while empty) keeps the history. opts.done: the
/// text for success (what changed; a function of the receipt is allowed);
/// opts.next: { label, href } | { label, onclick }, the suggested next step.
function txRow(out, label, opts = {}, ...extra) {
  const row = h("div", { class: "tx" });
  const status = h("span", { class: "pill pending" }, "Waiting for the wallet");
  const head = h("div", { class: "txhead" }, status, h("span", null, label));
  row.append(head, ...extra);
  out.prepend(row);
  const cap = label ? label[0].toUpperCase() + label.slice(1) : "Transaction";
  const t = toast(`${cap}: confirm in your wallet`, { kind: "pending" });
  let link = null;
  const nextNode = () => {
    const n = opts.next;
    if (!n) return null;
    return n.href ? h("a", { class: "btn sm", href: n.href }, n.label) : h("button", { type: "button", class: "btn sm", onclick: n.onclick }, n.label);
  };
  return {
    row,
    fail(pill, e, iface) {
      // A revert read from the receipt: decode it with the app's errors.
      const m = typeof e === "string" && e.match(/^reverted with (0x[0-9a-fA-F]{8,})$/);
      if (m) { const d = errText({ data: m[1] }, iface); if (d.startsWith("reverted:")) e = d; }
      const f = typeof e === "string" ? { text: e, fix: null } : friendlyError(e, iface, opts);
      status.className = "pill bad";
      status.textContent = pill;
      row.append(h("div", { class: "note err" }, f.text, f.fix ? [" ", f.fix] : null));
      t.update(`${cap}: ${pill.toLowerCase()}. ${f.text}`, "bad", link, f.fix ? f.fix.cloneNode(true) : null);
      return null;
    },
    sent(env, hash) {
      status.textContent = "Sent";
      link = env.net.explorer ? `${env.net.explorer}/tx/${hash}` : null;
      head.append(link ? h("a", { class: "mono", href: link, target: "_blank", rel: "noopener", "aria-label": `Transaction ${short(hash)} on Voyager` }, short(hash)) : h("span", { class: "mono" }, short(hash)), copyBtn(hash, "transaction hash"));
      t.update(`${cap}: sent, waiting for a block`, "pending", link);
    },
    ok(rc) {
      status.className = "pill ok";
      status.textContent = `Succeeded in block ${group(rc.blockNumber)}`;
      const done = typeof opts.done === "function" ? opts.done(rc) : opts.done;
      if (done || opts.next) row.append(h("div", { class: "txdone" }, done || null, nextNode()));
      t.update(done ? `${cap}: done. ${done}` : `${cap}: succeeded in block ${group(rc.blockNumber)}`, "ok", link, nextNode());
      return rc;
    },
  };
}

/// One call of a batch: the EVM transaction ethers would send, with a label
/// for the list the user sees. `fn` may be a signature for overloaded names.
export async function callOf(contract, fn, args, label, value = 0n) {
  const tx = await contract.getFunction(fn).populateTransaction(...args, ...(value ? [{ value }] : []));
  return { to: tx.to, data: tx.data, value, label };
}

/// Run calls as ONE wallet transaction (EIP-5792 wallet_sendCalls: the
/// Starknet account executes them in order, atomically). The row lists the
/// calls while the wallet is open. A provider without wallet_sendCalls
/// (error 4200 or -32601 before anything is sent) gets one eth_sendTransaction
/// per call instead. Returns the receipt, or null when not sent or reverted.
export async function runBatch(env, out, label, calls, iface, opts = {}) {
  const n = calls.length;
  const t = txRow(out, label, opts,
    h("div", { class: "faint sm" }, n === 1 ? "1 transaction, 1 call:" : `1 transaction, ${n} calls, executed in order (if one reverts, none applies):`),
    h("ol", { class: "calls sm" }, calls.map((c) => h("li", { class: "mono" }, c.label))));
  let hash;
  try {
    const r = await env.shim.request({ method: "wallet_sendCalls", params: [{
      version: "2.0.0", chainId: "0x" + BigInt(env.net.chain_id).toString(16), from: account(env), atomicRequired: true,
      calls: calls.map((c) => ({ to: c.to, data: c.data, ...(c.value ? { value: "0x" + BigInt(c.value).toString(16) } : {}) })),
    }] });
    hash = r.id;
  } catch (e) {
    if (e && (e.code === 4200 || e.code === -32601)) {
      t.row.remove();
      return runEach(env, out, calls, iface, opts);
    }
    return t.fail("Not sent", e, iface);
  }
  t.sent(env, hash);
  const rc = await ethersOf(env).waitForTransaction(hash);
  if (rc && rc.status === 1) return t.ok(rc);
  return t.fail("Reverted", (await revertReason(env, hash)) || "reverted", iface);
}

/// Run Starknet calls of native contracts (no EVM layer: the STRK token's
/// `lock_and_delegate`, vSTRK's `delegate`) as ONE wallet transaction.
/// calls: [{ contract_address, entry_point, calldata: hex[], label }]. Checked
/// with starknet_estimateFee first (a failure is shown, nothing sent).
/// Returns the receipt, or null when not sent or reverted.
export async function runStarknet(env, out, label, calls, opts = {}) {
  const t = txRow(out, label, opts,
    h("div", { class: "faint sm" }, calls.length === 1 ? "1 transaction, 1 Starknet call:" : `1 transaction, ${calls.length} Starknet calls, executed in order:`),
    h("ol", { class: "calls sm" }, calls.map((c) => h("li", { class: "mono" }, c.label || c.entry_point))));
  let hash;
  try {
    if (!env.shim.signer) throw new Error("connect a Starknet wallet first");
    const raw = calls.map(({ contract_address, entry_point, calldata }) => ({ contract_address, entry_point, calldata }));
    await env.shim.estimateCalls(raw);
    hash = "0x" + BigInt(await env.shim.signer.execute(raw)).toString(16).padStart(64, "0");
  } catch (e) {
    return t.fail("Not sent", e);
  }
  t.sent(env, hash);
  const rc = await ethersOf(env).waitForTransaction(hash);
  if (rc && rc.status === 1) return t.ok(rc);
  return t.fail("Reverted", (await revertReason(env, hash)) || "reverted");
}

async function runEach(env, out, calls, iface, opts = {}) {
  const s = await signerOf(env);
  let rc = null;
  for (const [i, c] of calls.entries()) {
    rc = await runTx(env, out, c.label, () => s.sendTransaction({ to: c.to, data: c.data, value: c.value || 0n }), iface, i === calls.length - 1 ? opts : {});
    if (!rc) return null;
  }
  return rc;
}

async function revertReason(env, hash) {
  try {
    const rc = await env.rpc.call("starknet_getTransactionReceipt", [hash]);
    const data = rc.revert_reason ? F.revertData(rc.revert_reason) : null;
    if (data) return `reverted with 0x${[...data].map((b) => b.toString(16).padStart(2, "0")).join("")}`;
    return rc.revert_reason ? String(rc.revert_reason).slice(0, 300) : null;
  } catch (e) {
    return null;
  }
}

/// The approval `spender` needs to pull `amount` of `token` from the
/// account: [] when the allowance already covers it, else [approve call]
/// to put in front of the action's call (runBatch).
export async function approveCalls(env, token, spender, amount, spenderName) {
  const allowed = await token.contract.allowance(account(env), spender);
  if (allowed >= amount) return [];
  return [await callOf(token.contract, "approve", [spender, amount], `${token.symbol}.approve(${spenderName || short(spender)}, ${fmt(amount, token.decimals)} ${token.symbol})`)];
}

/// A button that runs `fn` with the button disabled and errors shown in `out`.
export function action(text, out, fn, cls = "btn primary sm") {
  const b = h("button", { type: "button", class: cls }, text);
  b.addEventListener("click", async () => {
    b.disabled = true;
    try {
      await fn();
    } catch (e) {
      const f = friendlyError(e);
      out.prepend(h("div", { class: "res bad", role: "alert" }, h("span", { class: "rv" }, "Not sent"), h("span", null, f.text, f.fix ? [" ", f.fix] : null)));
    } finally {
      b.disabled = false;
    }
  });
  return b;
}

/// Seconds as "3 d 4 h" style text.
export function duration(sec) {
  sec = Number(sec);
  if (sec <= 0) return "0 s";
  const d = Math.floor(sec / 86400), hh = Math.floor((sec % 86400) / 3600), m = Math.floor((sec % 3600) / 60), s = sec % 60;
  return [d && `${d} d`, hh && `${hh} h`, m && `${m} min`, !d && !hh && s && `${s} s`].filter(Boolean).join(" ");
}
