// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

contract Coin2 {
    mapping(address => uint256) public balanceOf;
    struct Info { uint256 share; bool active; }
    mapping(address => Info) infos;
    function transferFrom(address from, address to, uint256 v) external returns (bool) {
        if (balanceOf[from] < v) return false;
        balanceOf[from] -= v; balanceOf[to] += v; return true;
    }
    function info(address a) external view returns (Info memory) { return infos[a]; }
}

contract U {
    Coin2 coin;
    uint256 public collected;
    uint256 public last;

    // a memory array filled from calls and read in a second loop
    function snapshot(address[] calldata who) external returns (uint256 sum) {
        uint256[] memory b = new uint256[](who.length);
        for (uint256 i = 0; i < who.length; i++) b[i] = coin.balanceOf(who[i]);
        for (uint256 i = 0; i < who.length; i++) if (b[i] > sum) sum = b[i];
    }
    // the memory array has a fixed place that is read after the loop
    function first(address a, uint256 n) external returns (uint256) {
        uint256[] memory b = new uint256[](2);
        b[0] = 7;
        for (uint256 i = 0; i < n; i++) b[1] = coin.balanceOf(a);
        return b[0];
    }
    // counts only transfers that worked
    function collect(address[] calldata from, uint256 v) external {
        for (uint256 i = 0; i < from.length; i++) if (coin.transferFrom(from[i], address(this), v)) collected += v;
    }
    // a struct as return value
    function shares(address[] calldata who) external returns (uint256 sum) {
        for (uint256 i = 0; i < who.length; i++) { Coin2.Info memory f = coin.info(who[i]); if (f.active) sum += f.share; }
        last = sum;
    }
}
