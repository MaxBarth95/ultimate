// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
contract Z {
    // the array is read before the loop, so that only the write in the loop looks unused
    function afterRead(uint256 n, uint256 k) external pure returns (uint256) {
        uint256[2] memory a = [uint256(9), 9]; uint256 s = a[k % 2];
        for (uint256 i = 0; i < n; i++) a[i % 2] = i;
        return a[1] + s - 9;
    }
    function afterReadDyn(uint256 n, uint256 k) external pure returns (uint256) {
        uint256[] memory a = new uint256[](2); a[k % 2] = 0; uint256 s = a[k % 2];
        for (uint256 i = 0; i < n; i++) a[i % 2] = i;
        return a[1] + s;
    }
    // the write before the loop looks unused
    function before(uint256 n, uint256 k) external pure returns (uint256 r) {
        uint256[2] memory a = [uint256(9), 9]; r = a[k % 2]; a[k % 2] = 5;
        for (uint256 i = 0; i < n; i++) r = a[(i + k) % 2];
    }
}
