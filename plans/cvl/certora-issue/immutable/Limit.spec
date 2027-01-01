methods {
    function limit() external returns (uint256) envfree;
    function value() external returns (uint256) envfree;
}

// Both are true.
invariant limitIsSeven() limit() == 7;
invariant valueAtMostSeven() value() <= 7;
