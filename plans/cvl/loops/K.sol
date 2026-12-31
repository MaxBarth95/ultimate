// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// loops whose storage has hooks, see k.spec; each function has a storage variable of its own, so that only its hooks matter
contract K {
    uint256 public total; uint256[] a; uint256 public b; uint256 c; uint256 d; uint256 e; uint256 f; uint256 g; uint256 h; uint256 limit;

    function store(uint256 n) external { for (uint256 i = 0; i < n; i++) total = i; }
    function fill(uint256 n, uint256 v) external { for (uint256 i = 0; i < n; i++) a[i] = v; }
    function cell(uint256 k) external view returns (uint256) { return a[k]; }
    function read(uint256 n) external view returns (uint256 r) { for (uint256 i = 0; i < n; i++) if (b > i) r++; }
    function nested(uint256 n, uint256 m) external { for (uint256 i = 0; i < n; i++) for (uint256 j = 0; j < m; j++) c = j; }
    function stop(uint256 n, uint256 k) external { for (uint256 i = 0; i < n; i++) { d = i; if (i == k) break; } }
    function checked(uint256 n, uint256 k) external { for (uint256 i = 0; i < n; i++) { e = i; require(i != k); } }
    function guess(uint256 n) external { for (uint256 i = 0; i < n; i++) f = i; }
    function lag(uint256 n) external { for (uint256 i = 0; i < n; i++) g = i; }
    function late(uint256 n) external { for (uint256 i = 0; i < n; i++) h = i; limit = 5; }
}
