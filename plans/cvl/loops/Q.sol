// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// each false rule needs several rounds; the values of a round are often needed by the next round only
contract Q {
    uint256 public up; uint256 public down; uint256[] arr; mapping(uint256 => uint256) public m; uint128 pa; uint128 pb; bool flag; uint256 last;
    struct P { uint256 a; uint256 b; } mapping(uint256 => P) ps;
    function goUp(uint256 n) external { for (uint256 i = 0; i < n; i++) up = i; }
    function goDown(uint256 n) external { for (uint256 i = 0; i < n; i++) down = i; }
    function mul(uint256 n) external pure returns (uint256 s) { s = 1; for (uint256 i = 0; i < n; i++) s = s * 3; }
    function mulVar(uint256 n, uint256 k) external pure returns (uint256 s) { s = 1; for (uint256 i = 0; i < n; i++) s = s * k; }
    function sub(uint256 n, uint256 s) external pure returns (uint256) { for (uint256 i = 0; i < n; i++) s = s - 2; return s; }
    function small(uint256 n) external pure returns (uint8 s) { for (uint256 i = 0; i < n; i++) s += 50; }
    function signed(uint256 n) external pure returns (int256 s) { for (uint256 i = 0; i < n; i++) s -= 1; }
    function branch(uint256 n) external pure returns (uint256 a, uint256 b) { for (uint256 i = 0; i < n; i++) { if (i % 2 == 0) a += 1; else b += 1; } }
    function tern(uint256 n) external pure returns (uint256 r) { for (uint256 i = 0; i < n; i++) r = i > 2 ? r + 1 : r; }
    function toggle(uint256 n) external pure returns (uint256 r) { bool b; for (uint256 i = 0; i < n; i++) { if (b) r += 1; b = !b; } }
    function delay(uint256 n) external pure returns (uint256 z) { uint256 x; uint256 y; for (uint256 i = 0; i < n; i++) { z = y; y = x; x = i + 1; } }
    function pushes(uint256 n) external { delete arr; for (uint256 i = 0; i < n; i++) arr.push(i); }
    function len() external view returns (uint256) { return arr.length; }
    function chain(uint256 n) external view returns (uint256 k) { for (uint256 i = 0; i < n; i++) k = m[k]; }
    function packed(uint256 n) external returns (uint128) { pa = 0; pb = 0; for (uint256 i = 0; i < n; i++) { pa += 1; pb += pa; } return pb; }
    function flags(uint256 n) external returns (uint256 r) { flag = false; for (uint256 i = 0; i < n; i++) { if (flag) r++; flag = !flag; } }
    function stop(uint256 n) external pure returns (uint256 x) { for (uint256 i = 0; i < n; i++) { if (x == 4) revert(); x++; } }
    function nested(uint256 n) external pure returns (uint256 r) { for (uint256 i = 0; i < n; i++) for (uint256 j = 0; j < i; j++) r++; }
    function structs(uint256 n) external returns (uint256) { ps[1].a = 0; ps[1].b = 0; for (uint256 i = 0; i < n; i++) { ps[1].b += ps[1].a; ps[1].a = 1; } return ps[1].b; }
    function mask(uint256 n) external pure returns (uint256 x) { for (uint256 i = 0; i < n; i++) { unchecked { x = (x + 1) & 7; } } }
    function hashes(uint256 n) external pure returns (uint256 r) { bytes32 h; for (uint256 i = 0; i < n; i++) { if (h != 0) r++; h = keccak256(abi.encode(h, i)); } }
}
