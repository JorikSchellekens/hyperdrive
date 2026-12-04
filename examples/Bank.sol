// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Token} from "./Token.sol";

interface IOracle {
    function price() external view returns (uint256);
}

contract Oracle is IOracle {
    uint256 public price = 3;

    function set(uint256 p) external {
        price = p;
    }
}

/// Holds Token deposits and values them with an Oracle: calls between
/// contracts, views (staticcall), bubbling errors and try/catch.
contract Bank {
    Token public immutable token;
    IOracle public oracle;
    mapping(address => uint256) public deposits;

    event Deposit(address indexed who, uint256 amount);
    event Withdraw(address indexed who, uint256 amount);

    constructor(Token t, IOracle o) {
        token = t;
        oracle = o;
    }

    function deposit(uint256 amount) external {
        require(token.transferFrom(msg.sender, address(this), amount), "transferFrom");
        deposits[msg.sender] += amount;
        emit Deposit(msg.sender, amount);
    }

    function withdraw(uint256 amount) external {
        deposits[msg.sender] -= amount;
        token.transfer(msg.sender, amount);
        emit Withdraw(msg.sender, amount);
    }

    /// staticcall into the oracle.
    function value(address who) external view returns (uint256) {
        return deposits[who] * oracle.price();
    }

    function reserves() external view returns (uint256) {
        return token.balanceOf(address(this));
    }

    function self() external view returns (address) {
        return address(this);
    }

    /// A state change inside a static call fails that call only.
    function tryWriteInView() external view returns (bool ok) {
        (ok,) = address(oracle).staticcall(abi.encodeCall(Oracle.set, (5)));
    }

    /// The callee's revert reason, caught.
    function tryPay(address to, uint256 amount) external returns (string memory) {
        try token.transfer(to, amount) {
            return "paid";
        } catch Error(string memory reason) {
            return reason;
        } catch (bytes memory data) {
            return string(abi.encodePacked("raw ", data.length));
        }
    }

    /// A call to an address without code succeeds with no data.
    function poke(address a) external returns (bool ok, uint256 len) {
        bytes memory r;
        (ok, r) = a.call("");
        len = r.length;
    }
}
