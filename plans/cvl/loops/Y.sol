// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
interface Src { function get() external returns (uint256); }
contract Y {
    // the second round sees what the first one wrote
    function seen(uint256 n) external pure returns (bool changed) {
        uint256[] memory a = new uint256[](4); uint256 f;
        for (uint256 i = 0; i < n; i++) { if (i == 0) f = a[1]; else if (a[1] != f) changed = true; a[1] = i + 1; }
    }
    function seenDyn(uint256 n) external pure returns (bool changed) {
        uint256[] memory a = new uint256[](4); uint256 f;
        for (uint256 i = 0; i < n; i++) { if (i == 0) f = a[1]; else if (a[1] != f) changed = true; a[i % 2] = i + 1; }
    }
    // the same with a fixed array and changing index
    function seenFix(uint256 n) external pure returns (bool changed) {
        uint256[2] memory a = [uint256(9), 9]; uint256 f;
        for (uint256 i = 0; i < n; i++) { if (i == 0) f = a[1]; else if (a[i % 2] != f) changed = true; a[i % 2] = i + 1; }
    }
    // two loops: the array is filled, then read
    function twice(uint256 n) external pure returns (bool changed) {
        uint256[] memory a = new uint256[](4);
        for (uint256 i = 0; i < n; i++) a[i % 4] = i + 1;
        for (uint256 i = 1; i < 4; i++) if (a[i] != a[0]) changed = true;
    }
}
