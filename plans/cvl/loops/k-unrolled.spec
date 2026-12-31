// hooks that a loop cannot be kept for yet; run.log has to name a reason for each of the three
methods { function b() external returns (uint256) envfree; }
ghost mapping(uint256 => mathint) copy;
invariant copyIsPositive(uint256 i) copy[i] >= 0;
function other() returns uint256 { return b(); }
hook Sstore a[INDEX uint256 i] uint256 v { requireInvariant copyIsPositive(i); copy[i] = v; }
hook Sstore total uint256 v { require other() == 0; }
rule fillBad(uint256 n, uint256 v) { env e; fill(e, n, v); assert v != 3; }
rule storeBad(uint256 n) { env e; store(e, n); assert n != 1; }
