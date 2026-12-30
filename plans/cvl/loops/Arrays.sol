// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
contract A {
    struct P { uint256 a; bool b; }
    uint256 public last;
    function words(uint256[] calldata xs) external { last = xs.length; }
    function mem(uint256[] memory xs) external { last = xs.length; }
    function addrs(address[] calldata xs) external { last = xs.length; }
    function structs(P[] calldata xs) external { last = xs.length; }
    function strs(string[] calldata xs) external { last = xs.length; }
    function one(string calldata xs) external { last = bytes(xs).length; }
    function ret(uint256 n) external pure returns (uint256[] memory r) { r = new uint256[](n); }
}
