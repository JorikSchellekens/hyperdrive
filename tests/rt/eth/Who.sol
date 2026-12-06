// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Address mode (hyperdrive.toml `[addresses]`): how accounts and contracts
/// appear as msg.sender, tx.origin, typed address arguments, call targets
/// and value recipients: a copy of tests/rt/Who.sol, built with
/// `ethereum_accounts = true` (./hyperdrive.toml).
contract Who {
    event Seen(address indexed sender, address indexed origin, address arg);

    mapping(address => uint256) public hits;
    address public deployer;
    Child public child;

    constructor() {
        deployer = msg.sender;
        child = new Child();
    }

    function seen(address arg) external returns (address, address) {
        hits[msg.sender] += 1;
        emit Seen(msg.sender, tx.origin, arg);
        return (msg.sender, tx.origin);
    }

    /// A dynamic signature: its typed entry point runs the shared codec.
    function note(address arg, string calldata text) external returns (address, uint256) {
        hits[arg] += bytes(text).length;
        return (msg.sender, hits[arg]);
    }

    /// The child sees this contract as msg.sender (an inner call).
    function viaChild() external view returns (address, address) {
        return child.whoCalls();
    }

    function pay(address payable to) external payable {
        (bool ok, ) = to.call{value: msg.value}("");
        require(ok);
    }

    function isContract(address a) external view returns (bool) {
        return a.code.length > 0;
    }
}

contract Child {
    function whoCalls() external view returns (address, address) {
        return (msg.sender, tx.origin);
    }
}
