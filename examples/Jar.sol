// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// selfdestruct with Cancun semantics (EIP-6780): the balance goes to the
/// beneficiary, the contract and its storage stay.
contract Jar {
    address public owner;
    uint256 public deposits;

    constructor() {
        owner = msg.sender;
    }

    function deposit() external payable {
        deposits += 1;
    }

    function smash(address payable to) external {
        require(msg.sender == owner, "not owner");
        selfdestruct(to);
    }
}
