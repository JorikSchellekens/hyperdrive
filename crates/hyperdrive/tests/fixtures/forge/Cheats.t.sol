// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";

/// Fixture for crates/hyperdrive/tests/foundry.rs: cheatcodes on Cairo.
/// `test_*` must pass; `test_Fails_*` must fail with the reason the
/// integration test expects.
contract Box {
    uint256 public value;
    address public lastSender;

    event Stored(address indexed by, uint256 value);

    error TooBig(uint256 value);

    function store(uint256 v) external payable {
        if (v > 100) revert TooBig(v);
        value = v;
        lastSender = msg.sender;
        emit Stored(msg.sender, v);
    }

    function when() external view returns (uint256, uint256) {
        return (block.timestamp, block.number);
    }
}

interface VmExtra {
    function etch(address target, bytes calldata code) external;
}

contract CheatsTest is Test {
    Box box;
    address alice = makeAddr("alice");

    event Stored(address indexed by, uint256 value);

    function setUp() public {
        box = new Box();
        box.store(1);
    }

    /// makeAddr names an account, so it can receive value. An address no
    /// account has cannot: the payment fails and nothing moves (HD0112).
    function test_PayMadeAddr() public {
        address payable bob = payable(makeAddr("bob"));
        vm.deal(address(this), 3);
        bob.transfer(2);
        assertEq(bob.balance, 2);
        (bool ok, ) = payable(address(0x1234567)).call{value: 1}("");
        assertTrue(!ok);
        assertEq(address(this).balance, 1);
    }

    function test_StateFromSetUp() public view {
        assertEq(box.value(), 1);
        assertEq(box.lastSender(), address(this));
    }

    function test_Prank() public {
        vm.prank(alice);
        box.store(2);
        assertEq(box.lastSender(), alice);
        box.store(3);
        assertEq(box.lastSender(), address(this));
    }

    function test_ExpectRevertAndEmit() public {
        vm.expectRevert(abi.encodeWithSelector(Box.TooBig.selector, 101));
        box.store(101);
        vm.expectEmit(true, false, false, true, address(box));
        emit Stored(address(this), 5);
        box.store(5);
    }

    function test_WarpRollDeal() public {
        vm.warp(1_900_000_000);
        vm.roll(77);
        (uint256 t, uint256 n) = box.when();
        assertEq(t, 1_900_000_000);
        assertEq(n, 77);
        vm.deal(alice, 5 ether);
        assertEq(alice.balance, 5 ether);
    }

    function test_KeysAndStrings() public {
        (address a, uint256 pk) = makeAddrAndKey("signer");
        bytes32 digest = keccak256("message");
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(pk, digest);
        assertEq(ecrecover(digest, v, r, s), a);
        assertEq(vm.toString(address(0x52908400098527886E0F7030069857D2E4169EE7)), "0x52908400098527886E0F7030069857D2E4169EE7");
        assertEq(vm.toString(uint256(42)), "42");
        assertApproxEqAbs(uint256(100), 103, 3);
        assertEq(vm.load(address(box), bytes32(0)), bytes32(uint256(1)));
    }

    function testFuzz_Bound(uint256 x, string memory s) public pure {
        x = bound(x, 10, 20);
        assertGe(x, 10);
        assertLe(x, 20);
        assertEq(bytes(s).length, bytes(s).length);
    }

    function test_Fails_Eq() public pure {
        assertEq(uint256(1), 2, "one");
    }

    function test_Fails_Revert() public {
        box.store(500);
    }

    function test_Fails_Unsupported() public {
        VmExtra(address(vm)).etch(address(1), hex"00");
    }
}
