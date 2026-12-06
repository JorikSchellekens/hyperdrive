// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Deployed at Foundry's cheatcode address so that it has code: solc checks
/// `extcodesize` before calls that return nothing (`vm.label(...)`). Test
/// contracts never reach it: runtime/forge.cairo answers their cheatcode
/// calls in their own frame. Other contracts that call it get
/// HdUnsupportedCheatcode, which `hyperdrive test` reports by name.
contract HdVm {
    error HdUnsupportedCheatcode(bytes4 selector);

    fallback() external {
        revert HdUnsupportedCheatcode(msg.sig);
    }
}
