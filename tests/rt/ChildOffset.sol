// SPDX-License-Identifier: MIT
pragma solidity ^0.8.14;

/// The contract ChildOffset creates.
contract Leaf {
    address public creator;
    uint256 public tag;

    constructor() {
        creator = msg.sender;
        tag = 7;
    }
}

/// Seaport's ConduitController constructor, reduced: it hashes the child's
/// creation code, then creates the child with CREATE2. solc's via-IR
/// optimizer binds `dataoffset("Leaf")` to one variable that both copies of
/// the code read (`let _4 := dataoffset(..)`, `datacopy(_5, _4, _2)`,
/// `datacopy(_6, _4, _2)`), so the lowering sees the child only after
/// hd-lower's dataprop pass puts the offset back at each use.
contract ChildOffset {
    bytes32 public immutable leafCodeHash;
    address public immutable first;
    Leaf[] public leaves;

    constructor() {
        leafCodeHash = keccak256(type(Leaf).creationCode);
        first = address(new Leaf{salt: bytes32(0)}());
    }

    /// ConduitController.createConduit, reduced: CREATE2 at a caller-chosen salt.
    function make(bytes32 salt) external returns (address leaf) {
        Leaf l = new Leaf{salt: salt}();
        leaves.push(l);
        leaf = address(l);
    }

    function count() external view returns (uint256) {
        return leaves.length;
    }
}
