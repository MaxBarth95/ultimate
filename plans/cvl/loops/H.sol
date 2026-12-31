// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// loops that read balances, or access other storage than the hooks of h.spec are about
contract H {
    uint256[] list;
    uint256 public total;
    mapping(address => uint256) paid;

    function rich(uint256 n, uint256 limit) external view returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) if (address(this).balance >= limit) r++;
    }

    function mine(uint256 n, address a) external view returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) if (msg.sender == a) r++;
    }

    // the loop reads the list, which has no hook; total has one, but is not in the loop
    function count(uint256 v) external returns (uint256 r) {
        for (uint256 i = 0; i < list.length; i++) if (list[i] == v) r++;
        total = r;
    }

    // the loop writes total, so its hook is a part of each round
    function hooked(uint256 n) external { for (uint256 i = 0; i < n; i++) total = i; }

    // the hook is on another part of the storage than the one that the loop writes
    function pay(address[] calldata who, uint256 v) external { for (uint256 i = 0; i < who.length; i++) paid[who[i]] = v; }
}
