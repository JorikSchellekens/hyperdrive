// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A small ERC20 with extras that exercise most of the language:
/// mappings, strings, dynamic arrays, structs, loops, signed math, hashing.
contract Token {
    string public name;
    string public symbol;
    uint8 public constant decimals = 18;
    uint256 public totalSupply;
    address public immutable minter;

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    struct Checkpoint {
        uint64 seq;
        uint192 total;
    }
    Checkpoint[] public checkpoints;
    address[] public holders;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    error InsufficientBalance(address who, uint256 have, uint256 want);

    constructor(string memory name_, string memory symbol_, uint256 supply) {
        name = name_;
        symbol = symbol_;
        minter = msg.sender;
        _mint(msg.sender, supply);
    }

    function _mint(address to, uint256 amount) internal {
        if (balanceOf[to] == 0) holders.push(to);
        balanceOf[to] += amount;
        totalSupply += amount;
        checkpoints.push(Checkpoint(uint64(checkpoints.length), uint192(totalSupply)));
        emit Transfer(address(0), to, amount);
    }

    function mint(address to, uint256 amount) external {
        require(msg.sender == minter, "only minter");
        _mint(to, amount);
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _transfer(msg.sender, to, amount);
        return true;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 a = allowance[from][msg.sender];
        if (a != type(uint256).max) {
            require(a >= amount, "allowance");
            allowance[from][msg.sender] = a - amount;
        }
        _transfer(from, to, amount);
        return true;
    }

    function _transfer(address from, address to, uint256 amount) internal {
        uint256 b = balanceOf[from];
        if (b < amount) revert InsufficientBalance(from, b, amount);
        unchecked {
            balanceOf[from] = b - amount;
        }
        if (balanceOf[to] == 0 && amount > 0) holders.push(to);
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }

    function holderCount() external view returns (uint256) {
        return holders.length;
    }

    /// Sum of balances over all recorded holders (a loop over storage).
    function sumBalances() external view returns (uint256 s) {
        for (uint256 i = 0; i < holders.length; i++) {
            if (holders[i] == address(0)) continue;
            s += balanceOf[holders[i]];
        }
    }

    function topHolders(uint256 n) external view returns (address[] memory out, uint256[] memory amounts) {
        if (n > holders.length) n = holders.length;
        out = new address[](n);
        amounts = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = holders[i];
            amounts[i] = balanceOf[holders[i]];
        }
    }

    function describe(address who) external view returns (string memory) {
        return string.concat(name, ":", symbol, " balance ", _toString(balanceOf[who]));
    }

    function _toString(uint256 v) internal pure returns (string memory) {
        if (v == 0) return "0";
        uint256 len;
        for (uint256 t = v; t != 0; t /= 10) len++;
        bytes memory b = new bytes(len);
        while (v != 0) {
            b[--len] = bytes1(uint8(48 + v % 10));
            v /= 10;
        }
        return string(b);
    }

    function digest(bytes calldata data, uint256 salt) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(data, salt));
    }

    function signedMath(int256 a, int256 b) external pure returns (int256 q, int256 r, int256 s, bool lt) {
        q = a / b;
        r = a % b;
        s = a >> 3;
        lt = a < b;
    }

    function kind(uint256 x) external pure returns (string memory) {
        if (x % 15 == 0) return "fizzbuzz";
        if (x % 5 == 0) return "buzz";
        if (x % 3 == 0) return "fizz";
        return "number";
    }

    function lastCheckpoint() external view returns (uint64, uint192) {
        Checkpoint storage c = checkpoints[checkpoints.length - 1];
        return (c.seq, c.total);
    }
}
