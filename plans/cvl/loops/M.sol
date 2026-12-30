// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// loops with steps other than 1, arrays, memory, storage arrays, and loops that change what they compare with
contract M {
    uint256[] public list;
    uint256 public total;
    mapping(address => uint256) public paid;

    function byTwo(uint256 n) external pure returns (uint256 i) { for (i = 0; i < n; i += 2) {} }

    function down(uint256 n) external pure returns (uint256 i) { i = n; while (i > 3) { unchecked { i -= 3; } } }

    function shrink(uint256 n) external pure returns (uint256 i) { while (i < n) { i++; n--; } }

    function wraps(uint8 n) external pure returns (uint256 r) { unchecked { uint8 i = 250; while (i != n) { i++; r++; } } }

    function doWhile(uint256 n) external pure returns (uint256 r) { do { r++; } while (r < n); }

    function sum(uint256[] calldata xs) external { for (uint256 i = 0; i < xs.length; i++) total += xs[i]; }

    function sumMemory(uint256[] memory xs) external { for (uint256 i = 0; i < xs.length; i++) total += xs[i]; }

    function sumList() external { for (uint256 i = 0; i < list.length; i++) total += list[i]; }

    function pay(address[] calldata who, uint256 v) external { for (uint256 i = 0; i < who.length; i++) paid[who[i]] += v; }

    function find(uint256[] calldata xs, uint256 x) external pure returns (bool) {
        for (uint256 i = 0; i < xs.length; i++) if (xs[i] == x) return true;
        return false;
    }

    function fill(uint256 n) external pure returns (uint256) {
        uint256[] memory a = new uint256[](4);
        for (uint256 i = 0; i < n; i++) a[i % 4] = i;
        return a[1];
    }

    function swap(uint256 n) external pure returns (uint256 a, uint256 b) {
        a = 1; b = 2;
        for (uint256 i = 0; i < n; i++) (a, b) = (b, a);
    }
}
