// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
contract N9 {
    struct P { uint256 a; uint256 b; }
    // length from an argument
    function fill(uint256 m, uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](m); for (uint256 i = 0; i < n; i++) a[i] = i + 1; return a[0]; }
    function untouched(uint256 m, uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](m); for (uint256 i = 1; i < n; i++) a[i] = i; return a[0]; }
    // length of an array argument, as in most real code
    function copy(uint256[] calldata x) external pure returns (uint256) { uint256[] memory a = new uint256[](x.length); for (uint256 i = 0; i < x.length; i++) a[i] = x[i]; return a[0]; }
    // a write before the second array
    function two(uint256 m, uint256 n) external pure returns (uint256) { uint256[] memory a = new uint256[](m); a[0] = 7; uint256[] memory b = new uint256[](m); for (uint256 i = 0; i < n; i++) b[i] = i; return a[0] + b[0]; }
    // new in the loop
    function inner(uint256 n) external pure returns (uint256 s) { for (uint256 i = 0; i < n; i++) { uint256[] memory b = new uint256[](2); s += b[1]; b[1] = 1; } }
    function byt(uint256 n) external pure returns (bytes1) { bytes memory a = new bytes(40); for (uint256 i = 1; i < n; i++) a[i] = 0x01; return a[0]; }
    function structs(uint256 n) external pure returns (uint256) { P[] memory a = new P[](3); for (uint256 i = 0; i < n; i++) a[1].b = i; return a[1].b; }
    // a real copy of an argument
    function real(uint256[3] calldata x, uint256 n) external pure returns (uint256) { uint256[3] memory a = x; for (uint256 i = 0; i < n; i++) a[1] = i; return a[0]; }
    function realDyn(uint256[] memory a, uint256 n) external pure returns (uint256) { uint256 f = a[0]; for (uint256 i = 1; i < n; i++) a[i] = i; return a[0] - f; }
}
