function anything() returns uint256 { uint256 x; return x; }
methods { function step(uint256 x) internal returns (uint256) => anything(); }
// two calls of the summary may give different values: a loop that keeps the variable x would hide this
rule stepsDiffer(uint256 n) { env e; assert useStep(e, n) == 0 || useStep(e, n) == 1; }
