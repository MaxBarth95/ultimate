methods {
    function total() external returns (uint256) envfree;
    function other() external returns (uint256) envfree;
    function marks(uint256) external returns (uint256) envfree;
}
rule totalGrowsOk(method f) { env e; calldataarg a; mathint t = total(); f(e, a); assert total() >= t; }
rule totalSameBad(method f) { env e; calldataarg a; mathint t = total(); f(e, a); assert total() < t + 3; }
invariant marksOk(uint256 k) marks(k) == 0 || marks(k) == 5;
invariant marksBad(uint256 k) k == 2 => marks(k) == 0;
