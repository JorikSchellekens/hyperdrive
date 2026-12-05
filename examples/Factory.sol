// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A contract that deploys contracts: `new` becomes a Starknet deployment
/// of the child's class, registered at the address CREATE would give it.
contract Pair {
    address public factory;
    uint256 public id;

    constructor(uint256 id_) {
        factory = msg.sender;
        id = id_;
    }
}

contract Factory {
    Pair[] public pairs;

    event Created(address pair, uint256 id);

    function create() external returns (Pair p) {
        p = new Pair(pairs.length);
        pairs.push(p);
        emit Created(address(p), pairs.length - 1);
    }

    function count() external view returns (uint256) {
        return pairs.length;
    }
}
