// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

import {IOracle} from "./IOracle.sol";

/// A Chainlink price feed proxy on Starknet (a native Cairo contract), as
/// the Solidity side sees it through hyperdrive's generated adapter
/// (hyperdrive.toml, link CHAINLINK_ETH_USD). `latest_round_data` returns
/// `Round { round_id: felt252, answer: u128, block_num: u64, started_at:
/// u64, updated_at: u64 }`; round_id is a felt (phase and round packed, over
/// 2^128), so it is read as bytes32.
interface IStarknetAggregator {
    function latestRoundData()
        external
        view
        returns (bytes32 roundId, uint128 answer, uint64 blockNum, uint64 startedAt, uint64 updatedAt);
    function decimals() external view returns (uint8);
}

/// A Morpho Blue oracle (IOracle) from one Chainlink feed on Starknet: the
/// collateral's price in USD, with the loan token taken as 1 USD.
///
///     price = answer * 10^(36 + loanDecimals - collateralDecimals - feedDecimals)
///
/// An answer of 0 or older than MAX_AGE seconds reverts.
///
/// Chainlink's Starknet proxies are read-access controlled: on Sepolia,
/// has_access(<a contract>, []) on the ETH/USD proxy returns false, and a
/// deployment of this oracle on a devnet fork of Sepolia reverts in price().
/// Calls with caller 0 (off-chain reads) pass. Use it only after Chainlink
/// adds the oracle's Starknet address to the proxy's access list; prefer
/// PragmaOracle.
contract ChainlinkStarknetOracle is IOracle {
    IStarknetAggregator public immutable FEED;
    uint8 public immutable COLLATERAL_DECIMALS;
    uint8 public immutable LOAN_DECIMALS;
    uint256 public immutable MAX_AGE;

    error NoPrice();
    error StalePrice(uint64 updatedAt);
    error BadConfig();

    constructor(IStarknetAggregator feed, uint8 collateralDecimals, uint8 loanDecimals, uint256 maxAge) {
        if (address(feed) == address(0) || maxAge == 0 || collateralDecimals > 36 || loanDecimals > 36) revert BadConfig();
        FEED = feed;
        COLLATERAL_DECIMALS = collateralDecimals;
        LOAN_DECIMALS = loanDecimals;
        MAX_AGE = maxAge;
    }

    /// @inheritdoc IOracle
    function price() external view returns (uint256) {
        (, uint128 answer,,, uint64 updatedAt) = FEED.latestRoundData();
        if (answer == 0) revert NoPrice();
        if (updatedAt < block.timestamp && block.timestamp - updatedAt > MAX_AGE) revert StalePrice(updatedAt);
        uint256 up = 36 + uint256(LOAN_DECIMALS);
        uint256 down = uint256(COLLATERAL_DECIMALS) + FEED.decimals();
        if (up >= down) return uint256(answer) * 10 ** (up - down);
        return uint256(answer) / 10 ** (down - up);
    }
}
