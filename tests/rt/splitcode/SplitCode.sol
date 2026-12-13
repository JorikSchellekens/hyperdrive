// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Creation from stored creation code, as Balancer v2's and Pendle v2's
// BaseSplitCodeFactory do it (written for this test): a creation code is
// kept in two code-data contracts made with CodeDeployer's 32-byte init
// code, read back with extcodecopy, followed by the ABI-encoded
// constructor arguments and created with create or create2.

contract Pool {
    uint256 public a;
    address public owner;
    string public name;

    constructor(uint256 a_, address owner_, string memory name_) payable {
        require(a_ != 13, "unlucky");
        a = a_;
        owner = owner_;
        name = name_;
    }

    function bump() external returns (uint256) {
        a += 1;
        return a;
    }

    function value() external view returns (uint256) {
        return address(this).balance;
    }
}

library CodeDeployer {
    // PUSH1 0x20 CODESIZE SUB DUP1 PUSH1 0x20 PUSH1 0 CODECOPY PUSH1 0 RETURN, padded with INVALID.
    bytes32 private constant INIT = 0x602038038060206000396000f3fefefefefefefefefefefefefefefefefefefe;

    function deploy(bytes memory code) internal returns (address d) {
        bytes32 init = INIT;
        assembly {
            let n := mload(code)
            mstore(code, init)
            d := create(0, code, add(n, 32))
            mstore(code, n)
        }
        require(d != address(0), "code deploy failed");
    }

    /// The two halves, in place, as BaseSplitCodeFactory.setCreationCode does.
    function split(bytes memory code) internal returns (address a, uint256 sa, address b, uint256 sb) {
        sa = code.length / 2;
        sb = code.length - sa;
        bytes memory ca;
        assembly {
            ca := code
            mstore(ca, sa)
        }
        a = deploy(ca);
        bytes memory cb;
        bytes32 last;
        assembly {
            cb := add(code, sa)
            last := mload(cb)
            mstore(cb, sb)
        }
        b = deploy(cb);
        assembly {
            mstore(ca, add(sa, sb))
            mstore(cb, last)
        }
    }

    function read(address a, uint256 sa, address b, uint256 sb, bytes memory args) internal view returns (bytes memory c) {
        uint256 n = sa + sb;
        c = new bytes(n + args.length);
        assembly {
            extcodecopy(a, add(c, 32), 0, sa)
            extcodecopy(b, add(add(c, 32), sa), 0, sb)
        }
        for (uint256 i = 0; i < args.length; i++) {
            c[n + i] = args[i];
        }
    }
}

/// Stores creation code it is given (as Pendle's BaseSplitCodeFactoryContract).
contract Store {
    event Stored(address a, uint256 sa, address b, uint256 sb);

    function store(bytes calldata code) external returns (address a, uint256 sa, address b, uint256 sb) {
        (a, sa, b, sb) = CodeDeployer.split(code);
        emit Stored(a, sa, b, sb);
    }

    function keep(bytes calldata d) external returns (address) {
        return CodeDeployer.deploy(d);
    }
}

/// Hands Pool's creation code to a Store (the deployer's script on Ethereum).
contract Setup {
    address public a;
    uint256 public sa;
    address public b;
    uint256 public sb;

    function run(Store s) external {
        (a, sa, b, sb) = s.store(type(Pool).creationCode);
    }

    function halves() external view returns (address, uint256, address, uint256) {
        return (a, sa, b, sb);
    }
}

/// Creates Pools from the stored halves (as PendleMarketFactoryV7Upg):
/// it embeds no creation code.
contract Factory {
    address public immutable A;
    uint256 public immutable SA;
    address public immutable B;
    uint256 public immutable SB;
    address public last;

    constructor(Setup s) {
        (A, SA, B, SB) = s.halves();
    }

    function make(uint256 x, string calldata n) external returns (address p) {
        bytes memory init = CodeDeployer.read(A, SA, B, SB, abi.encode(x, msg.sender, n));
        assembly {
            p := create(0, add(init, 32), mload(init))
        }
        last = p;
    }

    function make2(bytes32 salt, uint256 x, string calldata n) external payable returns (address p) {
        bytes memory init = CodeDeployer.read(A, SA, B, SB, abi.encode(x, msg.sender, n));
        uint256 v = msg.value;
        assembly {
            p := create2(v, add(init, 32), mload(init), salt)
        }
        require(p != address(0), "create2 failed");
        last = p;
    }

    function predict(bytes32 salt, uint256 x, address who, string calldata n) external view returns (address) {
        bytes32 h = keccak256(CodeDeployer.read(A, SA, B, SB, abi.encode(x, who, n)));
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, h)))));
    }

    function code() external view returns (bytes32 h, uint256 sizeA, uint256 sizeB, bytes32 ha, bytes32 hb) {
        h = keccak256(CodeDeployer.read(A, SA, B, SB, ""));
        address a = A;
        address b = B;
        assembly {
            sizeA := extcodesize(a)
            sizeB := extcodesize(b)
            ha := extcodehash(a)
            hb := extcodehash(b)
        }
    }

    function bumpLast() external returns (uint256) {
        return Pool(last).bump();
    }
}

/// Balancer v2's BasePoolFactory: the constructor stores the creation code
/// it embeds (`type(Pool).creationCode`), later creates from the halves.
contract EmbeddingFactory {
    address public immutable A;
    uint256 public immutable SA;
    address public immutable B;
    uint256 public immutable SB;

    constructor() {
        (A, SA, B, SB) = CodeDeployer.split(type(Pool).creationCode);
    }

    function make(uint256 x, string calldata n) external returns (address p) {
        bytes memory init = CodeDeployer.read(A, SA, B, SB, abi.encode(x, msg.sender, n));
        assembly {
            p := create(0, add(init, 32), mload(init))
        }
        require(p != address(0), "create failed");
    }

    /// The whole embedded creation code as code data: init code longer than
    /// the child's, written over the copy of it, is still code data.
    function whole() external returns (address d, uint256 size, bytes32 hash) {
        d = CodeDeployer.deploy(type(Pool).creationCode);
        size = d.code.length;
        hash = d.codehash;
    }
}

/// Code data read back as bytes (SSTORE2-style): extcode* and a call.
contract Data {
    function probe(address d) external view returns (uint256 size, bytes32 hash, bytes memory code) {
        assembly {
            size := extcodesize(d)
            hash := extcodehash(d)
        }
        code = d.code;
    }

    function poke(address d) external returns (bool ok, bytes memory ret) {
        (ok, ret) = d.call(hex"1234");
    }
}
