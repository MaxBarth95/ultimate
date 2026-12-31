// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

contract V {
    struct P { uint256 a; uint256 b; }

    function dynArray(uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](4); a[1] = 9; for (uint256 i = 0; i < n; i++) a[i % 4] = i; return a[1]; }
    function dynFixed(uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](4); a[1] = 9; for (uint256 i = 0; i < n; i++) a[1] = i; return a[1]; }
    function fixArray(uint256 n) external pure returns (uint256) { uint256[2] memory a = [uint256(9), 9]; for (uint256 i = 0; i < n; i++) a[i % 2] = i; return a[1]; }
    function fixFixed(uint256 n) external pure returns (uint256) { uint256[2] memory a = [uint256(9), 9]; for (uint256 i = 0; i < n; i++) a[1] = i; return a[1]; }
    function field(uint256 n) external pure returns (uint256) { P memory p = P(9, 9); for (uint256 i = 0; i < n; i++) p.b = i; return p.b; }
    function addUp(uint256 n) external pure returns (uint256) { P memory p = P(9, 9); for (uint256 i = 0; i < n; i++) p.b += 1; return p.b; }
    function readIn(uint256 n) external pure returns (uint256 r) { P memory p = P(9, 9); r = 9; for (uint256 i = 0; i < n; i++) { r = p.b; p.b = i; } }
}
