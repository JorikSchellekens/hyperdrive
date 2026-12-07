// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Linked external libraries (as Aave v3's Pool links SupplyLogic and
// BorrowLogic): each library is its own class, reached by library call with
// delegatecall semantics: the library's code runs on the caller's storage,
// at the caller's address, with the caller's msg.sender and msg.value.

library Counting {
    struct Book {
        mapping(address => uint256) counts;
        uint256 total;
    }

    event Counted(address indexed who, uint256 by, uint256 total);

    error TooMany(uint256 by);

    // External: called by DELEGATECALL at the library's linked address.
    function bump(Book storage b, address who, uint256 by) external returns (uint256) {
        if (by > 1000) revert TooMany(by);
        b.counts[who] += by;
        b.total += by;
        emit Counted(who, by, b.total);
        return b.total;
    }

    function countOf(Book storage b, address who) external view returns (uint256) {
        return b.counts[who];
    }

    // A library calling another linked library.
    function bumpTwice(Book storage b, address who, uint256 by) external returns (uint256) {
        uint256 t = Doubling.twice(by);
        b.counts[who] += t;
        b.total += t;
        return b.total;
    }

    // What the library sees of its frame: the caller's address and sender.
    function frame() external view returns (address self, address sender) {
        return (address(this), msg.sender);
    }
}

// Internal only: inlined, never linked (unoptimized Yul still evaluates
// `Capped` in `Capped.cap(x)` as a dead linkersymbol).
library Capped {
    function cap(uint256 x) internal pure returns (uint256) {
        return x > 100 ? 100 : x;
    }
}

library Doubling {
    function twice(uint256 x) external pure returns (uint256) {
        return 2 * x;
    }
}

contract Linked {
    using Counting for Counting.Book;

    Counting.Book private book;
    uint256 public last;

    function bump(uint256 by) external returns (uint256) {
        last = book.bump(msg.sender, by);
        return last;
    }

    function bumpTwice(uint256 by) external returns (uint256) {
        last = book.bumpTwice(msg.sender, by);
        return last;
    }

    function countOf(address who) external view returns (uint256) {
        return book.countOf(who);
    }

    function capped(uint256 by) external returns (uint256) {
        last = book.bump(msg.sender, Capped.cap(by));
        return last;
    }

    function total() external view returns (uint256) {
        return book.total;
    }

    function frame() external view returns (address self, address sender, bool same) {
        (self, sender) = Counting.frame();
        same = self == address(this);
    }

    function libraryHasCode() external view returns (bool) {
        return address(Counting).code.length > 0;
    }
}
