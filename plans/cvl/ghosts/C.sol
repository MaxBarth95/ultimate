// SPDX-License-Identifier: GPL-3.0-only
pragma solidity >= 0.8.2;
contract C {
    mapping(address => uint) public bal;
    uint public total;
    function add(uint a) public { bal[msg.sender] += a; total += a; }
}
