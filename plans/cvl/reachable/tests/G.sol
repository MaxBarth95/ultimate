// SPDX-License-Identifier: GPL-3.0-only
pragma solidity >= 0.8.2;
contract G {
    uint x; bool locked; uint8 phase; mapping(address => uint) bal; uint total; uint transient t; uint seen;
    function getX() public view returns (uint) { return x; }
    function start() public { require(phase == 0); locked = true; phase = 1; }
    function set(uint v) public { require(!locked); require(v <= 5); x = v; }
    function fin() public { require(phase == 1); phase = 2; }
    function boost() public { require(phase == 2 && !locked); x = 100; }
    function useT() public { seen = t; t = 3; }
    function getSeen() public view returns (uint) { return seen; }
    function dep() public payable { bal[msg.sender] += msg.value; total += msg.value; }
    function getBal(address a) public view returns (uint) { return bal[a]; }
    function getTotal() public view returns (uint) { return total; }
}
