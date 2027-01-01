// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Limit {
    uint256 public immutable limit;
    uint256 public value;

    constructor() { limit = 7; }

    function set(uint256 x) external { require(x <= limit); value = x; }
}

// The same with an ordinary storage variable.
contract LimitControl {
    uint256 public limit;
    uint256 public value;

    constructor() { limit = 7; }

    function set(uint256 x) external { require(x <= limit); value = x; }
}
