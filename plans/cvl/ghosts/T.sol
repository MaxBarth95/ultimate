// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
contract T {
    address owner; uint8 level; int8 shift; mapping(uint256 => uint8) grades; bytes4 tag; uint256 wide;
    function set(uint8 l, int8 s, uint256 i) external { level = l; shift = s; grades[i] = l; wide = i; owner = msg.sender; }
}
