// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Logic behind a proxy: runs on the proxy's storage through delegatecall.
contract Logic {
    uint256 public count;
    address public lastCaller;
    /// Immutables are part of Logic's code, so the proxy sees Logic's value.
    uint256 public immutable step;

    event Bumped(address by, uint256 count);

    constructor(uint256 step_) {
        step = step_;
    }

    function stepUp() external returns (uint256) {
        count += step;
        return count;
    }

    function bump(uint256 by) external returns (uint256) {
        count += by;
        lastCaller = msg.sender;
        emit Bumped(msg.sender, count);
        return count;
    }

    function paid() external payable returns (uint256) {
        return msg.value;
    }

    function self() external view returns (address) {
        return address(this);
    }

    function fail() external pure {
        revert("logic failed");
    }
}

/// A minimal EIP-1967 style proxy: every call is delegated to the
/// implementation stored at a fixed slot.
contract Proxy {
    bytes32 internal constant IMPL = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

    constructor(address impl) {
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
