// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity >=0.8.13 <0.9.0;

// hyperdrive's minimal forge-std. Same import paths and names as Foundry's
// forge-std, so tests written against it also run with `forge test` once
// forge-std is installed (`forge install foundry-rs/forge-std`).

import {console} from "./console.sol";
import {console2} from "./console2.sol";
import {StdAssertions} from "./StdAssertions.sol";
import {StdCheats} from "./StdCheats.sol";
import {StdUtils} from "./StdUtils.sol";
import {Vm} from "./Vm.sol";
import {TestBase} from "./Base.sol";

abstract contract Test is TestBase, StdAssertions, StdCheats, StdUtils {
    bool public IS_TEST = true;
}
