// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Names {
    mapping(address => uint256) public x;
    mapping(address => uint256) public y;

    function set() external { x[msg.sender] = 1; y[msg.sender] = 2; }
}
