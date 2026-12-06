// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// An implementation with ERC-7201 namespaced storage (OpenZeppelin v5
/// style): a struct at a keccak-derived constant slot, with mappings and an
/// array inside. Its mapping slots become Poseidon slots (HD0123).
contract Members {
    /// @custom:storage-location erc7201:openzeppelin.storage.ERC20
    struct MembersStorage {
        mapping(address => uint256) shares;
        mapping(address => mapping(address => uint256)) votes;
        uint256 total;
        address[] list;
        string title;
    }

    // keccak256(abi.encode(uint256(keccak256("openzeppelin.storage.ERC20")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00;

    event Joined(address who, uint256 shares);

    function _s() private pure returns (MembersStorage storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function initialize(string calldata title) external {
        MembersStorage storage $ = _s();
        require(bytes($.title).length == 0, "initialized");
        $.title = title;
    }

    function join(uint256 shares) external {
        MembersStorage storage $ = _s();
        if ($.shares[msg.sender] == 0) {
            $.list.push(msg.sender);
        }
        $.shares[msg.sender] += shares;
        $.total += shares;
        emit Joined(msg.sender, shares);
    }

    function vote(address on, uint256 weight) external {
        MembersStorage storage $ = _s();
        require($.shares[msg.sender] >= weight, "too heavy");
        $.votes[on][msg.sender] = weight;
    }

    function sharesOf(address who) external view returns (uint256) {
        return _s().shares[who];
    }

    function votesOf(address on, address who) external view returns (uint256) {
        return _s().votes[on][who];
    }

    function info() external view returns (string memory, uint256, address[] memory) {
        MembersStorage storage $ = _s();
        return ($.title, $.total, $.list);
    }
}

/// A plain ERC-1967 proxy: only constant slots, so it is slot-mode neutral
/// and runs any implementation through delegatecall.
contract Proxy {
    bytes32 internal constant IMPL = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
    bytes32 internal constant ADMIN = 0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103;

    constructor(address impl) {
        assembly {
            sstore(IMPL, impl)
            sstore(ADMIN, caller())
        }
    }

    function upgradeTo(address impl) external {
        assembly {
            if iszero(eq(caller(), sload(ADMIN))) { revert(0, 0) }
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
