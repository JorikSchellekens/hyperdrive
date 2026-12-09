// Cartridge Controller (@cartridge/controller, pinned in package.json): a
// passkey Starknet account in an iframe from x.cartridge.gg, no browser
// extension. apps.js loads this module only when the user picks Controller
// or reconnects to it, so pages that never use it do not download it.
//
// The Controller object is a get-starknet wallet (asWalletStandard), so
// wallet.js connect() drives it with the same wallet_requestAccounts /
// wallet_addInvokeTransaction calls as Ready and Braavos: every send path of
// the apps (execute, wallet_sendCalls batches, register_account, value
// calls) is one wallet_addInvokeTransaction. No session policies: each
// transaction is approved by the user in the Controller window, as with an
// extension wallet.
//
// RPC: Controller's built-in Sepolia endpoint
// (api.cartridge.gg/x/starknet/sepolia/rpc/v0_9) answers HTTP 410
// "starknet sepolia is discontinued". `chains` entries replace the built-in
// endpoint of the same chain id, so the account uses the page's own RPC
// (net.rpc[0]); Controller reads its chain id with one starknet_chainId call.

import Controller from "@cartridge/controller";

export const NAME = "Controller";

let instance = null;

/// The wallet-standard object of the one Controller instance of this page.
export function controllerWallet(net) {
  if (!instance) {
    instance = new Controller({
      chains: [{ rpcUrl: net.rpc[0] }],
      defaultChainId: "0x" + BigInt(net.chain_id).toString(16),
    });
  }
  return instance.asWalletStandard();
}

/// Ends the Controller session of this site (its keychain storage too).
export async function disconnectController() {
  if (instance) await instance.disconnect();
}
