// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// memory copied in a round and read by the next one
contract C5 {
    struct P { uint256 a; uint256 b; }
    function grow(uint256 n) external pure returns (uint256) { bytes memory a = "x"; for (uint256 i = 0; i < n; i++) a = abi.encodePacked(a, uint8(1)); return a.length; }
    function fresh(uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](1); for (uint256 i = 0; i < n; i++) { uint256[] memory b = new uint256[](1); b[0] = a[0] + 1; a = b; } return a[0]; }
    function rec(uint256 n) external pure returns (uint256) { P memory p = P(0, 0); for (uint256 i = 0; i < n; i++) p = P(p.b, p.a + 1); return p.a; }
    function data(uint256 n, bytes calldata d) external pure returns (uint256 r) { bytes memory a; for (uint256 i = 0; i < n; i++) { if (a.length == d.length && i > 0) r++; a = d; } }
}
