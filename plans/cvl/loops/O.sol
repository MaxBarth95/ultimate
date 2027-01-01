// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// copies that look like the clearing of a new array, but are not one
contract O {
    // the memory was written before: a free pointer that was moved back
    function dirty(uint256 n) external pure returns (uint256 r) {
        uint256[] memory b;
        assembly { let p := mload(0x40) mstore(add(p, 0x40), 7) }
        b = new uint256[](2); r = 0;
        uint256[] memory c = new uint256[](2); c[0] = 5;
        for (uint256 i = 0; i < n; i++) c[1] = i;
        return b[1] + c[0];
    }
    // the source starts inside the arguments
    function source(uint256 n, uint256 x) external pure returns (uint256 r) {
        uint256[] memory a = new uint256[](2);
        assembly { calldatacopy(add(a, 0x20), 0x24, 0x40) }
        for (uint256 i = 0; i < n; i++) a[1] = i;
        return a[0];
    }
    // a length from an argument, the array is written before the loop
    function written(uint256 m, uint256 n) external pure returns (uint256) {
        uint256[] memory a = new uint256[](m); a[m - 1] = 3;
        for (uint256 i = 1; i < n; i++) a[0] = i;
        return a[m - 1];
    }
    // cleared only in some cases
    function either(bool c, uint256 n) external pure returns (uint256) {
        uint256[] memory a = new uint256[](2);
        if (c) a[0] = 4;
        for (uint256 i = 0; i < n; i++) a[1] = i;
        return a[0];
    }
    // the second array of a loop comes after that of the first
    function later(uint256[] calldata x) external pure returns (uint256 s) {
        uint256[] memory a = new uint256[](x.length);
        for (uint256 i = 0; i < x.length; i++) a[i] = 2;
        uint256[] memory b = new uint256[](x.length);
        for (uint256 i = 0; i < x.length; i++) b[i] = a[i] + 1;
        return b[0];
    }
    // the memory was written before, and the write is read, so that it is not dropped
    function used(uint256 n, uint256 k) external pure returns (uint256 r) {
        assembly { let p := mload(0x40) mstore(add(p, 0x40), 7) r := mload(add(p, mul(0x20, and(k, 3)))) }
        uint256[] memory b = new uint256[](2);
        for (uint256 i = 0; i < n; i++) b[0] = i;
        r = r * 100 + b[1];
    }
}
