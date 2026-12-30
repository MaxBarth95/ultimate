// SPDX-License-Identifier: GPL-3.0-only
pragma solidity >= 0.8.2;
contract R {
    uint x; uint hidden; mapping(address => uint) m; address immutable owner; uint last;
    constructor(uint k) { owner = msg.sender; hidden = k; last = block.timestamp; }
    function getX() public view returns (uint) { return x; }
    function getM(address a) public view returns (uint) { return m[a]; }
    function getLast() public view returns (uint) { return last; }
    function setHidden(uint v) public { require(v < 5); hidden = v; m[msg.sender] = v; }
    function useHidden() public { x = hidden; }
    function tick() public { require(block.timestamp >= last); last = block.timestamp; }
    receive() external payable { x = 7; }
}
