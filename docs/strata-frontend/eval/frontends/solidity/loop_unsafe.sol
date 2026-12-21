// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Handwritten: a loop with an invariant, postcondition wrong. Expected: the postcondition fails.
contract LoopUnsafe {
    /// @custom:strata requires n <= 1000
    /// @custom:strata ensures s == 2 * n + 1
    /// @custom:strata loop-invariant i <= n && s == 2 * i
    function twice(uint256 n) external pure returns (uint256 s) {
        s = 0;
        for (uint256 i = 0; i < n; i++) {
            s = s + 2;
        }
    }
}
