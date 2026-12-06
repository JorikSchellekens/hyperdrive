// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Revert locations (srcmap.rs): two custom-error reverts whose Cairo tails
// the compiler merges. From the M12a survey: USDe's `OnlyMinter()` was
// reported at the `CantRenounceOwnership()` line.
contract RevertSite {
    error OnlyMinter();
    error CantRenounce();

    address public minter;
    uint256 public total;

    function mint(uint256 a) external {
        if (msg.sender != minter) revert OnlyMinter();
        total += a;
    }

    function renounce() public view only {
        revert CantRenounce();
    }

    modifier only() {
        check();
        _;
    }

    function check() internal view {
        require(msg.sender != address(0), "zero");
    }
}
