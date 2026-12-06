// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Storage shapes whose slots solc computes with keccak256, all eligible for
/// Poseidon slots (HD0123): nested mappings, mappings to structs, dynamic
/// arrays and long strings inside mappings, string keys, and a slot
/// computed in inline assembly.
contract SlotLayout {
    struct Account {
        uint256 balance;
        address owner;
        uint64 nonce;
        bool frozen;
        uint256[] history;
        mapping(address => uint256) allowance;
        string note;
    }

    uint256 public total;
    mapping(address => mapping(address => uint256)) public allowed;
    mapping(address => Account) internal accounts;
    mapping(address => uint256[]) internal lists;
    mapping(string => uint256) public named;
    mapping(uint256 => mapping(uint256 => mapping(uint256 => uint256))) public cube;
    uint256[] public plain;
    mapping(address => uint256) public raw;

    function approve(address spender, uint256 v) external {
        allowed[msg.sender][spender] = v;
    }

    function open(uint64 nonce, string calldata note) external {
        Account storage a = accounts[msg.sender];
        a.owner = msg.sender;
        a.nonce = nonce;
        a.balance += 100;
        a.note = note;
        a.history.push(a.balance);
        total += 100;
    }

    function move(address to, uint256 v) external {
        Account storage a = accounts[msg.sender];
        require(!a.frozen, "frozen");
        a.balance -= v;
        accounts[to].balance += v;
        a.history.push(a.balance);
        a.allowance[to] += v;
    }

    function freeze() external {
        accounts[msg.sender].frozen = true;
    }

    function account(address who) external view returns (uint256, address, uint64, bool, uint256, string memory) {
        Account storage a = accounts[who];
        return (a.balance, a.owner, a.nonce, a.frozen, a.history.length, a.note);
    }

    function history(address who) external view returns (uint256[] memory) {
        return accounts[who].history;
    }

    function allowanceOf(address who, address to) external view returns (uint256) {
        return accounts[who].allowance[to];
    }

    function pushMany(uint256 n) external {
        for (uint256 i = 0; i < n; i++) {
            lists[msg.sender].push(i * i);
            plain.push(i);
        }
    }

    function popOne() external {
        lists[msg.sender].pop();
        plain.pop();
    }

    function setAt(uint256 i, uint256 v) external {
        lists[msg.sender][i] = v;
    }

    function listOf(address who) external view returns (uint256[] memory) {
        return lists[who];
    }

    function clear() external {
        delete lists[msg.sender];
        delete accounts[msg.sender].history;
    }

    function name(string calldata k, uint256 v) external {
        named[k] = v;
    }

    function fill(uint256 x, uint256 y, uint256 z) external {
        cube[x][y][z] = x * 100 + y * 10 + z;
        cube[x][y][z + 1] += 1;
    }

    /// The same slot as `raw[who]`, computed in assembly.
    function asmSet(address who, uint256 v) external {
        assembly ("memory-safe") {
            mstore(0, who)
            mstore(0x20, raw.slot)
            sstore(keccak256(0, 0x40), v)
        }
    }

    function asmGet(address who) external view returns (uint256 v) {
        assembly ("memory-safe") {
            mstore(0, who)
            mstore(0x20, raw.slot)
            v := sload(keccak256(0, 0x40))
        }
    }

    /// keccak256 of data (not a slot) keeps keccak.
    function digest(address who) external view returns (bytes32) {
        return keccak256(abi.encode(who, raw[who]));
    }
}
