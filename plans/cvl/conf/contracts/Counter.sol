// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

import "./Limits.sol";

interface Other { function ping() external; }

contract Counter {
    uint256 public count;
    mapping(bytes32 => bool) public seen;

    function add(uint256 n) external { require(n <= Limits.MAX); count += n; }

    function addAll(uint256[] calldata ns) external { for (uint256 i = 0; i < ns.length; i++) count += ns[i]; }

    function note(string calldata text) external { seen[keccak256(bytes(text))] = true; }

    function call(Other o) external { o.ping(); }
}
