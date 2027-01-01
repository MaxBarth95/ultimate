methods {
    function x(address) external returns (uint256) envfree;
    function y(address) external returns (uint256) envfree;
}

// Both are true.
invariant xSmall(address a) x(a) <= 1;
invariant ySmall(address a) y(a) <= 2;
