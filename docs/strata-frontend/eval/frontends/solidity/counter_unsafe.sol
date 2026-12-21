// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Handwritten: state variable and old(), postcondition off by one. Expected: fails.
contract CounterUnsafe {
    uint256 public x;

    /// @custom:strata requires x < 1000
    /// @custom:strata modifies x
    /// @custom:strata ensures x == old(x) + 2
    function inc() external {
        x = x + 1;
    }
}
