// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

import {IOracle} from "./IOracle.sol";

/// Pragma's oracle on Starknet, a native Cairo contract, as the Solidity
/// side sees it through hyperdrive's generated adapter (hyperdrive.toml,
/// link PRAGMA): `getDataMedian(0, pair)` calls
/// `get_data_median(DataType::SpotEntry(pair))`, whose calldata is
/// `[0, pair]` (the enum's variant index, then the pair id). The response
/// is `PragmaPricesResponse { price: u128, decimals: u32,
/// last_updated_timestamp: u64, num_sources_aggregated: u32,
/// expiration_timestamp: Option<u64> }`; the adapter reads the first four
/// fields in order and ignores the rest.
interface IPragmaOracle {
    function getDataMedian(uint8 dataType, uint128 pairId)
        external
        view
        returns (uint128 price, uint32 decimals, uint64 lastUpdatedTimestamp, uint32 numSourcesAggregated);
}

/// A Morpho Blue oracle (IOracle) from Pragma spot medians.
///
/// price() is the price of 1 unit of the collateral token in units of the
/// loan token, scaled by 1e36, as Morpho Blue requires:
///
///     price = base / quote * 10^(36 + loanDecimals - collateralDecimals)
///
/// where base is the USD price of the collateral (pair BASE_PAIR, e.g.
/// 'STRK/USD') and quote the USD price of the loan token (pair QUOTE_PAIR,
/// or exactly 1 USD when QUOTE_PAIR is 0), each with the decimals Pragma
/// reports for it. A median older than MAX_AGE seconds, from fewer than
/// MIN_SOURCES sources, or equal to 0 reverts: Morpho Blue then refuses
/// borrows and liquidations instead of using a bad price.
contract PragmaOracle is IOracle {
    /// DataType::SpotEntry's variant index.
    uint8 internal constant SPOT_ENTRY = 0;

    IPragmaOracle public immutable PRAGMA;
    /// Pragma pair id of the collateral token's USD price ('STRK/USD' as a short string).
    uint128 public immutable BASE_PAIR;
    /// Pragma pair id of the loan token's USD price; 0: the loan token is 1 USD.
    uint128 public immutable QUOTE_PAIR;
    uint8 public immutable COLLATERAL_DECIMALS;
    uint8 public immutable LOAN_DECIMALS;
    /// Seconds a median may age before price() reverts.
    uint256 public immutable MAX_AGE;
    uint32 public immutable MIN_SOURCES;

    error NoPrice(uint128 pair);
    error StalePrice(uint128 pair, uint64 lastUpdated);
    error TooFewSources(uint128 pair, uint32 sources);
    error BadConfig();

    constructor(
        IPragmaOracle pragma_,
        uint128 basePair,
        uint128 quotePair,
        uint8 collateralDecimals,
        uint8 loanDecimals,
        uint256 maxAge,
        uint32 minSources
    ) {
        if (address(pragma_) == address(0) || basePair == 0 || maxAge == 0 || minSources == 0) revert BadConfig();
        if (collateralDecimals > 36 || loanDecimals > 36) revert BadConfig();
        PRAGMA = pragma_;
        BASE_PAIR = basePair;
        QUOTE_PAIR = quotePair;
        COLLATERAL_DECIMALS = collateralDecimals;
        LOAN_DECIMALS = loanDecimals;
        MAX_AGE = maxAge;
        MIN_SOURCES = minSources;
    }

    /// @inheritdoc IOracle
    function price() external view returns (uint256) {
        (uint256 base, uint256 baseDecimals) = read(BASE_PAIR);
        (uint256 quote, uint256 quoteDecimals) = QUOTE_PAIR == 0 ? (uint256(1), uint256(0)) : read(QUOTE_PAIR);
        // 10^(36 + loan - collateral + quoteDecimals - baseDecimals), as a
        // multiplier when the exponent is at least 0, else as a divisor.
        uint256 up = 36 + uint256(LOAN_DECIMALS) + quoteDecimals;
        uint256 down = uint256(COLLATERAL_DECIMALS) + baseDecimals;
        if (up >= down) return base * 10 ** (up - down) / quote;
        return base / (quote * 10 ** (down - up));
    }

    /// The median of `pair` and its decimals, checked for age, sources and 0.
    function read(uint128 pair) public view returns (uint256 value, uint256 decimals) {
        (uint128 p, uint32 d, uint64 updated, uint32 sources) = PRAGMA.getDataMedian(SPOT_ENTRY, pair);
        if (p == 0) revert NoPrice(pair);
        if (sources < MIN_SOURCES) revert TooFewSources(pair, sources);
        // A timestamp ahead of the block (sequencer clock skew) counts as fresh.
        if (updated < block.timestamp && block.timestamp - updated > MAX_AGE) revert StalePrice(pair, updated);
        return (p, d);
    }
}
