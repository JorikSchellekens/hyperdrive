// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

import {PragmaOracle, IPragmaOracle} from "src/PragmaOracle.sol";
import {PragmaAggregatorV3} from "src/PragmaAggregatorV3.sol";
import {ChainlinkStarknetOracle, IStarknetAggregator} from "src/ChainlinkStarknetOracle.sol";
import {TestToken} from "src/TestToken.sol";
import {Faucet} from "src/Faucet.sol";

/// Stands in for Pragma's oracle with the interface the adapter presents,
/// so the oracle's arithmetic and checks run on Cairo and revm alike
/// (Oracles.scenario). Prices are set with an age in seconds before the
/// current block, since scenarios do not move the clock.
contract MockPragma is IPragmaOracle {
    struct Median {
        uint128 price;
        uint32 decimals;
        uint64 updated;
        uint32 sources;
    }

    mapping(uint128 => Median) public medians;

    function set(uint128 pair, uint128 p, uint32 decimals, uint64 age, uint32 sources) external {
        medians[pair] = Median(p, decimals, uint64(block.timestamp) - age, sources);
    }

    function setAhead(uint128 pair, uint128 p, uint32 decimals, uint64 ahead) external {
        medians[pair] = Median(p, decimals, uint64(block.timestamp) + ahead, 5);
    }

    function getDataMedian(uint8 dataType, uint128 pairId) external view returns (uint128, uint32, uint64, uint32) {
        require(dataType == 0, "spot only");
        Median memory m = medians[pairId];
        return (m.price, m.decimals, m.updated, m.sources);
    }
}

/// Stands in for a Chainlink feed proxy on Starknet.
contract MockAggregator is IStarknetAggregator {
    uint128 public answer;
    uint64 public updatedAt;
    uint8 public decimals;

    constructor(uint8 d) {
        decimals = d;
    }

    function set(uint128 a, uint64 age) external {
        answer = a;
        updatedAt = uint64(block.timestamp) - age;
    }

    function latestRoundData() external view returns (bytes32, uint128, uint64, uint64, uint64) {
        return (bytes32(uint256(2 ** 128 + 94512)), answer, uint64(block.number), updatedAt, updatedAt);
    }
}
