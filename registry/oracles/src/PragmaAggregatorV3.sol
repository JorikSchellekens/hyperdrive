// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

import {IPragmaOracle} from "./PragmaOracle.sol";

/// A Chainlink AggregatorV3-shaped price feed over one Pragma spot median,
/// for Ethereum contracts that read Chainlink feeds (ENS's price oracle
/// reads `latestAnswer()`, Compound III and AaveOracle read
/// `latestRoundData()` and expect 8 decimals).
///
/// Spec:
/// - constructor(pragma, pair, description, maxAge, minSources): pragma is
///   Pragma's oracle through hyperdrive's adapter (hyperdrive.toml, link
///   PRAGMA), pair a Pragma pair id ('STRK/USD' as a short string).
///   Reverts BadConfig() for a zero pragma, pair, maxAge or minSources.
/// - decimals() = 8, version() = 4, description() as given.
/// - latestAnswer(): Pragma's median for `pair`, rescaled from the decimals
///   Pragma reports to 8 (divided, rounding down, when Pragma reports more
///   than 8; multiplied when fewer), as int256.
/// - latestTimestamp(): the median's last update (Unix seconds).
/// - latestRound(): the round id, which is latestTimestamp(): Pragma has
///   no rounds, so a later update is a larger id.
/// - latestRoundData(): (roundId, answer, updatedAt, updatedAt, roundId),
///   with roundId as latestRound().
/// - getRoundData(id): latestRoundData() when id is the latest round,
///   else reverts NoDataPresent(): Pragma keeps no history.
/// - Every read checks the median as PragmaOracle does: NoPrice(pair) for a
///   price of 0, TooFewSources(pair, n) for fewer than minSources sources,
///   StalePrice(pair, updated) when it is more than maxAge seconds older
///   than the block (a timestamp ahead of the block counts as fresh).
///   Chainlink's own aggregators return stale data instead of reverting;
///   reverting makes a consumer refuse to price rather than use a bad price.
contract PragmaAggregatorV3 {
    /// DataType::SpotEntry's variant index.
    uint8 internal constant SPOT_ENTRY = 0;
    uint8 public constant decimals = 8;
    uint256 public constant version = 4;

    IPragmaOracle public immutable PRAGMA;
    uint128 public immutable PAIR;
    uint256 public immutable MAX_AGE;
    uint32 public immutable MIN_SOURCES;
    string public description;

    error NoPrice(uint128 pair);
    error StalePrice(uint128 pair, uint64 lastUpdated);
    error TooFewSources(uint128 pair, uint32 sources);
    error NoDataPresent();
    error BadConfig();

    constructor(IPragmaOracle pragma_, uint128 pair, string memory description_, uint256 maxAge, uint32 minSources) {
        if (address(pragma_) == address(0) || pair == 0 || maxAge == 0 || minSources == 0) revert BadConfig();
        PRAGMA = pragma_;
        PAIR = pair;
        MAX_AGE = maxAge;
        MIN_SOURCES = minSources;
        description = description_;
    }

    /// The checked median, rescaled to 8 decimals, and its update time.
    function _read() internal view returns (int256 answer, uint64 updated) {
        (uint128 p, uint32 d, uint64 u, uint32 sources) = PRAGMA.getDataMedian(SPOT_ENTRY, PAIR);
        if (p == 0) revert NoPrice(PAIR);
        if (sources < MIN_SOURCES) revert TooFewSources(PAIR, sources);
        if (u < block.timestamp && block.timestamp - u > MAX_AGE) revert StalePrice(PAIR, u);
        uint256 v = d >= decimals ? uint256(p) / 10 ** (d - decimals) : uint256(p) * 10 ** (decimals - d);
        return (int256(v), u);
    }

    function latestAnswer() external view returns (int256 answer) {
        (answer,) = _read();
    }

    function latestTimestamp() external view returns (uint256) {
        (, uint64 u) = _read();
        return u;
    }

    function latestRound() external view returns (uint256) {
        (, uint64 u) = _read();
        return u;
    }

    function latestRoundData()
        public
        view
        returns (uint80 roundId, int256 answer, uint256 startedAt, uint256 updatedAt, uint80 answeredInRound)
    {
        uint64 u;
        (answer, u) = _read();
        return (uint80(u), answer, u, u, uint80(u));
    }

    function getRoundData(uint80 id)
        external
        view
        returns (uint80 roundId, int256 answer, uint256 startedAt, uint256 updatedAt, uint80 answeredInRound)
    {
        (roundId, answer, startedAt, updatedAt, answeredInRound) = latestRoundData();
        if (id != roundId) revert NoDataPresent();
    }
}
