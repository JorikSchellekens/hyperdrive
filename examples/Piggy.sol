// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Native value: payable functions, msg.value, balances and sending value.
/// On Starknet the value is the network's value token (ETH or STRK), moved
/// by hyperdrive's value router (see `hyperdrive explain HD0110`).
contract Piggy {
    mapping(address => uint256) public deposits;

    event Deposited(address indexed who, uint256 amount);
    event Withdrawn(address indexed who, uint256 amount);

    function deposit() external payable {
        deposits[msg.sender] += msg.value;
        emit Deposited(msg.sender, msg.value);
    }

    function withdraw(uint256 amount) external {
        require(deposits[msg.sender] >= amount, "not that much");
        deposits[msg.sender] -= amount;
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok, "send failed");
        emit Withdrawn(msg.sender, amount);
    }

    /// Pass the attached value on to `to`.
    function forward(address to) external payable {
        (bool ok, ) = to.call{value: msg.value}("");
        require(ok, "forward failed");
    }

    function total() external view returns (uint256) {
        return address(this).balance;
    }

    function balanceOf(address a) external view returns (uint256) {
        return a.balance;
    }

    receive() external payable {
        deposits[msg.sender] += msg.value;
    }
}

/// Accepts value and counts it.
contract Payee {
    uint256 public received;

    receive() external payable {
        received += msg.value;
    }
}

/// Has no receive function: sending it value fails.
contract Refuser {
    function ping() external pure returns (uint256) {
        return 1;
    }
}
