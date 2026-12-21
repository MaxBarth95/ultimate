// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Handwritten: a branch, the result is the maximum. Expected: verified.
contract MaxSafe {
    /// @custom:strata ensures r >= a && r >= b
    /// @custom:strata ensures r == a || r == b
    function max(uint256 a, uint256 b) external pure returns (uint256 r) {
        if (a >= b) {
            r = a;
        } else {
            r = b;
        }
    }
}
