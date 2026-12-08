// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {TestToken} from "src/TestToken.sol";
import {Faucet} from "src/Faucet.sol";

/// The faucet's cooldown over time. Oracles.scenario covers the rest on
/// Cairo and revm; scenarios cannot move the clock.
contract FaucetTest is Test {
    TestToken usd;
    Faucet faucet;
    address bob = makeAddr("bob");
    address carol = makeAddr("carol");

    function setUp() public {
        vm.warp(1765000000);
        usd = new TestToken("Test USD", "tUSD", 18, address(this));
        faucet = new Faucet(usd, 100e18, 1 days);
        usd.mint(address(faucet), 1000e18);
    }

    function testClaimOncePerDay() public {
        vm.prank(bob);
        faucet.claim();
        assertEq(usd.balanceOf(bob), 100e18);
        assertEq(faucet.lastClaim(bob), block.timestamp);
        assertEq(faucet.cooldown(bob), 1 days);

        vm.warp(block.timestamp + 1 days - 1);
        assertEq(faucet.cooldown(bob), 1);
        vm.expectRevert(abi.encodeWithSelector(Faucet.Cooldown.selector, 1));
        vm.prank(bob);
        faucet.claim();

        vm.warp(block.timestamp + 1);
        assertEq(faucet.cooldown(bob), 0);
        vm.prank(bob);
        faucet.claim();
        assertEq(usd.balanceOf(bob), 200e18);
    }

    function testCooldownIsPerAccount() public {
        vm.prank(bob);
        faucet.claim();
        assertEq(faucet.cooldown(carol), 0);
        vm.prank(carol);
        faucet.claim();
        assertEq(usd.balanceOf(carol), 100e18);
    }

    function testNewPeriodAppliesAtOnce() public {
        vm.prank(bob);
        faucet.claim();
        vm.warp(block.timestamp + 1 hours);
        faucet.setPeriod(2 hours);
        assertEq(faucet.cooldown(bob), 1 hours);
        faucet.setPeriod(30 minutes);
        assertEq(faucet.cooldown(bob), 0);
        vm.prank(bob);
        faucet.claim();
        assertEq(usd.balanceOf(bob), 200e18);
    }

    function testOwnerOnly() public {
        vm.startPrank(bob);
        vm.expectRevert();
        faucet.setAmount(1);
        vm.expectRevert();
        faucet.setPeriod(1);
        vm.expectRevert();
        faucet.withdraw(bob, 1);
        vm.stopPrank();
        faucet.withdraw(carol, 1000e18);
        assertEq(usd.balanceOf(carol), 1000e18);
        vm.expectRevert(abi.encodeWithSelector(Faucet.Empty.selector, 0, 100e18));
        vm.prank(bob);
        faucet.claim();
    }
}
