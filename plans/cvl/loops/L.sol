// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

contract L {
    uint256 public total;
    uint256 public other;
    mapping(uint256 => uint256) public marks;

    function count(uint256 n) external pure returns (uint256 r) { while (r < n) r++; }

    function twoSteps(uint256 n) external pure returns (uint256 x, uint256 y) {
        for (uint256 i = 0; i < n; i++) { x++; y++; }
    }

    function skip(uint256 n) external pure returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) { if (i == 7) continue; r++; }
    }

    function stop(uint256 n) external pure returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) { if (i == 7) break; r++; }
    }

    function nested(uint256 n, uint256 m) external pure returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) { r++; for (uint256 j = 0; j < m; j++) r++; }
    }

    function store(uint256 n) external { for (uint256 i = 0; i < n; i++) total++; }

    function mark(uint256 n) external { for (uint256 i = 0; i < n; i++) marks[i] = 5; }

    function fail(uint256 n) external pure { for (uint256 i = 0; i < n; i++) require(i != 7); }

    function up(uint256 x, uint256 n) internal pure returns (uint256) { while (n > 0) { x++; n--; } return x; }

    function twice(uint256 a, uint256 b) external pure returns (uint256) { return up(up(0, a), b); }

    function fixedCount() external pure returns (uint256 r) { for (uint256 i = 0; i < 5; i++) r += 2; }
}
