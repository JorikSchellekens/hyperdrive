// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {INativeERC20} from "./INativeERC20.sol";

/// Sets up Starknet's native tokens for compiled contracts and reads them.
/// It names each token of ../sepolia.toml by address, so `hyperdrive deploy`
/// of this contract (as the HdRegistry admin) declares their adapter classes
/// and links their aliases in the deployment's transaction. Afterwards any
/// compiled contract can use the tokens at those addresses.
contract NativeTokens {
    INativeERC20 public constant STRK = INativeERC20(0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d);
    INativeERC20 public constant ETH = INativeERC20(0xd3fCc84644dDD6b96F7C741B1562B82f9e004DC7);
    INativeERC20 public constant USDC = INativeERC20(0xAa2A86c848e9d392bb0E3e237C008674fEeD8343);

    /// Balances of `who` in the three tokens (STRK and ETH: 18 decimals, USDC: 6).
    function balances(address who) external view returns (uint256 strk, uint256 eth, uint256 usdc) {
        return (STRK.balanceOf(who), ETH.balanceOf(who), USDC.balanceOf(who));
    }

    /// Decimals of the three tokens, read from the tokens.
    function decimals() external view returns (uint8 strk, uint8 eth, uint8 usdc) {
        return (STRK.decimals(), ETH.decimals(), USDC.decimals());
    }
}
