// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A price feed that, on Ethereum, lives at a fixed address.
contract PriceFeed {
    uint256 public price;
    address public owner;

    constructor(uint256 p) {
        price = p;
        owner = msg.sender;
    }

    function set(uint256 p) external {
        require(msg.sender == owner, "not owner");
        price = p;
    }
}

interface IPriceFeed {
    function price() external view returns (uint256);
}

/// Reads the feed through a hard-coded address, as many protocols do.
/// hyperdrive.toml links the address (see [links] FEED).
contract Feed {
    IPriceFeed constant FEED = IPriceFeed(0x5f4eC3Df9cbd43714FE2740f5E3616155c5b8419);

    function quote(uint256 amount) external view returns (uint256) {
        return amount * FEED.price() / 1e8;
    }

    function feed() external pure returns (address) {
        return address(FEED);
    }
}
