// SPDX-License-Identifier: GPL-3.0-only
pragma solidity >= 0.8.2;
contract T {
    uint last; uint lastB; bool back; bool same; bool jump; bool odd; address first; bool two; uint arg; bool argDiff; uint x; uint immutable lim;
    constructor(uint l) { require(l < 5); lim = l; last = block.timestamp; lastB = block.number; first = msg.sender; }
    function tick() public {
        if (block.timestamp < last) back = true;
        if (block.timestamp == last) same = true;
        if (block.number == lastB && block.timestamp != last) jump = true;
        last = block.timestamp; lastB = block.number;
    }
    function who() public { if (msg.sender == address(0) || msg.sender == address(this)) odd = true; if (msg.sender != first) two = true; }
    function setArg(uint v) public { if (arg != 0 && v != arg) argDiff = true; arg = v; }
    function setX(uint v) public { require(v <= lim); x = v; }
    function getBack() public view returns (bool) { return back; }
    function getSame() public view returns (bool) { return same; }
    function getJump() public view returns (bool) { return jump; }
    function getOdd() public view returns (bool) { return odd; }
    function getTwo() public view returns (bool) { return two; }
    function getArgDiff() public view returns (bool) { return argDiff; }
    function getX() public view returns (uint) { return x; }
}
