// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// What loops with hooks would look like, for step8b-design.md: the ghosts and the hook bodies are written into the contract by hand.
contract G {
    uint256 total; uint256[] a;
    uint256 gWrites; uint256 gSeen; mapping(uint256 => uint256) gA; uint256 gSum;
    function hooked(uint256 n) external { unchecked { for (uint256 i = 0; i < n; i++) { total = i; gSeen = i; gWrites = gWrites + 1; } } }
    function fill(uint256 n, uint256 v) external { for (uint256 i = 0; i < n; i++) { a[i] = v; gA[i] = v; } }
    function writes() external view returns (uint256) { return gWrites; }
    function insync() external view returns (bool) { return gSeen == total; }
    function cell(uint256 k) external view returns (uint256) { return a[k]; }
    function gCell(uint256 k) external view returns (uint256) { return gA[k]; }
}
