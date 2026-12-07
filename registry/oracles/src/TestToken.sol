// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {Ownable} from "@openzeppelin/contracts/access/Ownable.sol";

/// TEST TOKEN, NO VALUE. A plain OpenZeppelin ERC-20 that its owner mints
/// at will, for testnet markets that need a collateral token the deployer
/// can obtain (on Starknet Sepolia: "hyperdrive Test ETH", tETH, priced by
/// the ETH/USD feeds as if it were ETH).
contract TestToken is ERC20, Ownable {
    uint8 private immutable DECIMALS;

    constructor(string memory name_, string memory symbol_, uint8 decimals_, address owner_) ERC20(name_, symbol_) Ownable(owner_) {
        DECIMALS = decimals_;
    }

    function decimals() public view override returns (uint8) {
        return DECIMALS;
    }

    /// Owner only: create `amount` tokens for `to`.
    function mint(address to, uint256 amount) external onlyOwner {
        _mint(to, amount);
    }
}
