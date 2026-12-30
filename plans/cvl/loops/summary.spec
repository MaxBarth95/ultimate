methods {
    function count(uint256) external returns (uint256) envfree;
    function step(uint256 x) internal returns (uint256) => NONDET;
}
rule useStepBad(uint256 n) { env e; assert useStep(e, n) != 77; }
rule countOk(uint256 n) { assert count(n) == n; }
