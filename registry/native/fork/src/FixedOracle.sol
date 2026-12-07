// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A Morpho Blue oracle with a fixed price, for the devnet fork test only:
/// the price of 1 collateral unit in loan units, scaled by 1e36. A real
/// market uses a feed (registry/oracles: PragmaOracle).
contract FixedOracle {
    uint256 public immutable price;

    constructor(uint256 p) {
        price = p;
    }
}
