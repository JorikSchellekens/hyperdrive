// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Token} from "../Token.sol";

/// Foundry tests for Token.sol, run on the compiled Cairo by `hyperdrive test`.
contract TokenTest is Test {
    Token token;
    address alice = makeAddr("alice");
    address bob = makeAddr("bob");

    event Transfer(address indexed from, address indexed to, uint256 value);

    function setUp() public {
        token = new Token("Hyper", "HYP", 1_000_000);
        token.transfer(alice, 1_000);
    }

    function test_Metadata() public view {
        assertEq(token.name(), "Hyper");
        assertEq(token.symbol(), "HYP");
        assertEq(token.decimals(), 18);
        assertEq(token.minter(), address(this));
        assertEq(token.totalSupply(), 1_000_000);
    }

    function test_Transfer() public {
        vm.prank(alice);
        token.transfer(bob, 100);
        assertEq(token.balanceOf(alice), 900);
        assertEq(token.balanceOf(bob), 100);
        assertEq(token.holderCount(), 3);
    }

    function test_TransferEmits() public {
        vm.expectEmit(true, true, false, true, address(token));
        emit Transfer(alice, bob, 7);
        vm.prank(alice);
        token.transfer(bob, 7);
    }

    function test_RevertWhen_BalanceTooLow() public {
        vm.expectRevert(abi.encodeWithSelector(Token.InsufficientBalance.selector, bob, 0, 1));
        vm.prank(bob);
        token.transfer(alice, 1);
    }

    function test_RevertWhen_NotMinter() public {
        vm.startPrank(alice);
        vm.expectRevert("only minter");
        token.mint(alice, 5);
        vm.stopPrank();
        token.mint(alice, 5);
        assertEq(token.balanceOf(alice), 1_005);
    }

    function test_AllowanceFlow() public {
        vm.prank(alice);
        token.approve(bob, 50);
        vm.startPrank(bob);
        token.transferFrom(alice, bob, 20);
        vm.expectRevert(bytes("allowance"));
        token.transferFrom(alice, bob, 40);
        vm.stopPrank();
        assertEq(token.allowance(alice, bob), 30);
        assertEq(token.balanceOf(bob), 20);
    }

    function test_DealAndWarp() public {
        vm.deal(bob, 3 ether);
        assertEq(bob.balance, 3 ether);
        vm.deal(bob, 1 ether);
        assertEq(bob.balance, 1 ether);
        vm.warp(1_800_000_000);
        assertEq(block.timestamp, 1_800_000_000);
        vm.roll(42);
        assertEq(block.number, 42);
    }

    function test_SignedMath() public view {
        (int256 q, int256 r,, bool lt) = token.signedMath(-17, 5);
        assertEq(q, -3);
        assertEq(r, -2);
        assertTrue(lt);
    }

    function testFuzz_Transfer(uint256 amount) public {
        amount = bound(amount, 0, 1_000);
        vm.prank(alice);
        token.transfer(bob, amount);
        assertEq(token.balanceOf(alice) + token.balanceOf(bob), 1_000);
    }
}
