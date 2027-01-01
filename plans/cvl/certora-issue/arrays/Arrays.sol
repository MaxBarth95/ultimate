// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Arrays {
    struct P { uint256 a; bool b; }
    uint256 public last;

    function words(uint256[] calldata xs) external { last = xs.length; }
    function structs(P[] calldata xs) external { last = xs.length; }
    function strings(string[] calldata xs) external { last = xs.length; }
}
