// SPDX-License-Identifier: GPL-3.0-only
pragma solidity >= 0.8.2;
contract P {
    uint x; uint y; mapping(address => mapping(address => uint)) al; uint n;
    constructor() payable { require(msg.value == 10); }
    function set(uint v) public { x = v; }
    receive() external payable { y = msg.value; }
    function put(address b, uint v) public { require(v <= 5); al[msg.sender][b] = v; }
    function out() public { payable(msg.sender).transfer(1); }
    function many(uint k) public { for (uint i = 0; i < k; i++) { n += 2; } }
    function getX() public view returns (uint) { return x; }
    function getY() public view returns (uint) { return y; }
    function getN() public view returns (uint) { return n; }
    function getAl(address a, address b) public view returns (uint) { return al[a][b]; }
}
