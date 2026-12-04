// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The hello-world of hyperdrive: storage, arithmetic, events, reverts.
contract Counter {
    uint256 public count;
    address public owner;

    event Incremented(address indexed by, uint256 newCount);

    error NotOwner(address caller);

    constructor(uint256 start) {
        count = start;
        owner = msg.sender;
    }

    function increment() external returns (uint256) {
        count += 1;
        emit Incremented(msg.sender, count);
        return count;
    }

    function add(uint256 x) external returns (uint256) {
        count += x; // checked arithmetic: reverts on overflow
        return count;
    }

    function reset() external {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        count = 0;
    }
}
