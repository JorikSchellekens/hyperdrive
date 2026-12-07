// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity >=0.5.0;

/// Morpho Blue's oracle interface (morpho-blue/src/interfaces/IOracle.sol).
interface IOracle {
    /// The price of 1 asset of collateral token quoted in 1 asset of loan
    /// token, scaled by 1e36: 1e36 * 10^(loanDecimals - collateralDecimals)
    /// times the price in whole tokens.
    function price() external view returns (uint256);
}
