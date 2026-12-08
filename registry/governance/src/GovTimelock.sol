// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {TimelockController} from "@openzeppelin/contracts/governance/TimelockController.sol";

/// OpenZeppelin's TimelockController (v5.1.0, unmodified) under its own
/// name so `hyperdrive deploy` builds it from this file.
///
/// Setup for a Governor: deploy with `proposers = []`, `executors =
/// [address(0)]` (anyone may execute a ready operation) and `admin` = the
/// deployer; the admin grants PROPOSER_ROLE and CANCELLER_ROLE to the
/// Governor and renounces DEFAULT_ADMIN_ROLE. From then on only the
/// timelock itself administers its roles, through proposals.
contract GovTimelock is TimelockController {
    constructor(uint256 minDelay, address[] memory proposers, address[] memory executors, address admin)
        TimelockController(minDelay, proposers, executors, admin)
    {}
}
