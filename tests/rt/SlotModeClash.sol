// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// No scenario: Starknet deliberately differs from the EVM here. Code with
// Poseidon slots and code with keccak256 slots must never share storage;
// the slot-mode marker makes the second implementation behind a proxy
// revert instead of silently reading another layout (crates/hyperdrive/tests/scenarios.rs).

/// Mapping slots become Poseidon slots (slot mode poseidon).
contract PoseidonImpl {
    mapping(address => uint256) public counts;

    function bump() external returns (uint256) {
        return ++counts[msg.sender];
    }
}

/// The same layout, but the slot hash escapes, so it keeps keccak256 slots
/// (slot mode keccak).
contract KeccakImpl {
    mapping(address => uint256) public counts;

    function bump() external returns (uint256 n) {
        bytes32 slot;
        assembly ("memory-safe") {
            mstore(0, caller())
            mstore(0x20, counts.slot)
            slot := keccak256(0, 0x40)
            n := add(sload(slot), 1)
            sstore(slot, n)
        }
        require(slot != 0, "unreachable");
    }
}

/// Slot-mode neutral proxy.
contract ClashProxy {
    bytes32 internal constant IMPL = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

    constructor(address impl) {
        assembly {
            sstore(IMPL, impl)
        }
    }

    function upgradeTo(address impl) external {
        assembly {
            sstore(IMPL, impl)
        }
    }

    fallback() external payable {
        assembly {
            let impl := sload(IMPL)
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), impl, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
