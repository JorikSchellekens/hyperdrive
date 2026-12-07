// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {INativeERC20} from "@hyperdrive/native/INativeERC20.sol";

/// A vault over a native Starknet token (hyperdrive.toml links STRK; in
/// the local runner the native contract is the runner's value token). It
/// pulls the token from the caller with transferFrom, as a Morpho market
/// pulls collateral, and pays it back with transfer. The caller approves
/// the vault's Starknet address on the token itself.
contract NativeVault {
    INativeERC20 constant STRK = INativeERC20(0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d);

    mapping(address => uint256) public shares;

    function deposit(uint256 amount) external {
        require(STRK.transferFrom(msg.sender, address(this), amount), "pull failed");
        shares[msg.sender] += amount;
    }

    /// The same pull through a low-level call with Morpho's SafeTransferLib
    /// checks: the token has code, the call succeeds, and it returns true
    /// or nothing.
    function depositSafe(uint256 amount) external {
        require(address(STRK).code.length > 0, "no code");
        (bool ok, bytes memory ret) =
            address(STRK).call(abi.encodeCall(INativeERC20.transferFrom, (msg.sender, address(this), amount)));
        require(ok, "transferFrom reverted");
        require(ret.length == 0 || abi.decode(ret, (bool)), "transferFrom returned false");
        shares[msg.sender] += amount;
    }

    function withdraw(uint256 amount) external {
        shares[msg.sender] -= amount;
        require(STRK.transfer(msg.sender, amount), "pay failed");
    }

    function withdrawTo(address to, uint256 amount) external {
        shares[msg.sender] -= amount;
        require(STRK.transfer(to, amount), "pay failed");
    }

    function held() external view returns (uint256) {
        return STRK.balanceOf(address(this));
    }

    function balanceOf(address who) external view returns (uint256) {
        return STRK.balanceOf(who);
    }

    function allowanceOf(address who) external view returns (uint256) {
        return STRK.allowance(who, address(this));
    }
}
