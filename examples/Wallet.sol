// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The Solidity view of a native Cairo token. hyperdrive.toml links the
/// address below to the token through a generated adapter (link STRK).
interface IStarkToken {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
}

/// Holds and pays out a native Starknet token.
contract Wallet {
    IStarkToken constant STRK = IStarkToken(0x4718f5A0FC34cC1AF16A1cdEE98FfB20C31F5cd6);

    function fund() external payable {}

    function holdings() external view returns (uint256) {
        return STRK.balanceOf(address(this));
    }

    function balanceOf(address who) external view returns (uint256) {
        return STRK.balanceOf(who);
    }

    function pay(address to, uint256 amount) external {
        require(STRK.transfer(to, amount), "transfer failed");
    }
}
