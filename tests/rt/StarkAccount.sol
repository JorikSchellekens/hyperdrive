// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// An account whose Starknet address is above 2^160 (frank in the runner,
/// like every real Starknet account): contracts see it at its low 160 bits,
/// and value paid to msg.sender, msg.sender.balance and calls to msg.sender
/// must reach the account itself (rt::alias::resolve_adapter's
/// transaction-account rule). Compared against revm, balances included.
contract Till {
    mapping(address => uint256) public deposits;
    address public last;

    function deposit() external payable {
        deposits[msg.sender] += msg.value;
        last = msg.sender;
    }

    function withdraw(uint256 amount) external {
        deposits[msg.sender] -= amount;
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok, "send failed");
    }

    function senderBalance() external view returns (uint256) {
        return msg.sender.balance;
    }

    function poke() external returns (bool ok, uint256 len) {
        bytes memory ret;
        (ok, ret) = msg.sender.call("");
        len = ret.length;
    }

    function whoami() external view returns (address, address) {
        return (msg.sender, tx.origin);
    }

    function child() external returns (address) {
        return address(new Note());
    }
}

/// Created by Till.child(): records its creator.
contract Note {
    address public creator = msg.sender;
}
