// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

interface Other { function ping() external; }

// loops that are not kept, and one next to them that is
contract N {
    uint256 public total;
    uint256 public plain;

    function calls(Other o, uint256 n) external { for (uint256 i = 0; i < n; i++) o.ping(); }

    function sends(address payable a, uint256 n) external { for (uint256 i = 0; i < n; i++) a.transfer(1); }

    function around(Other o, uint256 n) external { for (uint256 i = 0; i < n; i++) { for (uint256 j = 0; j < n; j++) total++; o.ping(); } }

    function store(uint256 n) external { for (uint256 i = 0; i < n; i++) total++; }

    function step(uint256 x) internal pure returns (uint256) { if (x > 3) { return x * 2; } return x + 1; }

    function useStep(uint256 n) external pure returns (uint256 r) { for (uint256 i = 0; i < n; i++) r = step(r); }

    function count(uint256 n) external pure returns (uint256 r) { while (r < n) r++; }
}
