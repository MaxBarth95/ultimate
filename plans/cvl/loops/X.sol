// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
contract X {
    uint256 public c;
    mapping(uint256 => uint256) public m;
    function up(uint256 n) external { for (uint256 i = 0; i < n; i++) c++; }
    function down(uint256 n) external { for (uint256 i = 0; i < n; i++) c--; }
    function set(uint256 n) external { for (uint256 i = 0; i < n; i++) c = i; }
    function cell(uint256 n) external { for (uint256 i = 0; i < n; i++) m[7]++; }
    function local(uint256 n) external pure returns (uint256 r) { for (uint256 i = 0; i < n; i++) r += 2; }
    function mem(uint256 n, uint256 k) external pure returns (uint256) { uint256[2] memory a = [uint256(0), 0]; uint256 s = a[k % 2]; for (uint256 i = 0; i < n; i++) a[i % 2] += 1; return a[1] + s; }
}
