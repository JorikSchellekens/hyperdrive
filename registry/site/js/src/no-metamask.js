// Stands in for @starknet-io/get-starknet-virtual-wallet/metamask in the
// bundle. The MetaMask Snap adapter loads remote code at run time (module
// federation), which this site does not allow; Starknet wallets (Ready,
// Braavos, ...) are found through the wallet standard and window.starknet_*.
export const metaMaskVirtualWallet = () => null;
