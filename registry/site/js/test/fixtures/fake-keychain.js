// A stand-in for the Cartridge Controller keychain (x.cartridge.gg) in the
// apps e2e test: the page under test runs the real @cartridge/controller
// SDK, the test routes https://x.cartridge.gg/* here, and this page answers
// the SDK over the same penpal channel the real keychain uses. No network
// access to Cartridge.
//
// - connect: "logs in" the account the test sets as window.__hdAccount in
//   the served page and remembers it in this origin's localStorage, as the
//   real keychain does, so probe() on a reload finds it.
// - execute(calls, abis, details, sync): without session policies the SDK
//   first asks with sync=false; like the real keychain this answers
//   USER_INTERACTION_REQUIRED, the SDK opens the Controller window and asks
//   again with sync=true, which is the user's approval. That call is posted
//   to /__hd_execute, which the test routes to the mock chain.

import { connectToParent } from "@cartridge/penpal";

const KEY = "hd-fake-keychain-account";
const account = window.__hdAccount;
const log = (what) => fetch("/__hd_log", { method: "POST", body: JSON.stringify(what) });

connectToParent({
  methods: {
    probe: () => async () => {
      const a = localStorage.getItem(KEY);
      if (!a) throw new Error("not connected");
      return { code: "SUCCESS", address: a };
    },
    connect: () => async () => {
      localStorage.setItem(KEY, account);
      await log({ m: "connect" });
      return { code: "SUCCESS", address: account };
    },
    disconnect: () => async () => {
      localStorage.removeItem(KEY);
      await log({ m: "disconnect" });
    },
    reset: () => () => {},
    execute: () => async (calls, _abis, _details, sync) => {
      await log({ m: "execute", sync: !!sync });
      if (!sync) return { code: "USER_INTERACTION_REQUIRED", message: "approve in the Controller window" };
      const list = (Array.isArray(calls) ? calls : [calls]).map((c) => ({
        contract_address: c.contractAddress, entry_point: c.entrypoint, calldata: (c.calldata || []).map(String),
      }));
      const r = await fetch("/__hd_execute", { method: "POST", body: JSON.stringify(list) });
      return { code: "SUCCESS", transaction_hash: await r.text() };
    },
  },
});
