using Coin2 as c;
methods { function collected() external returns (uint256) envfree; function Coin2.balanceOf(address) external returns (uint256) envfree; }
rule snapshotOk(address[] w) { env e; require w.length == 0; assert snapshot(e, w) == 0; }
rule firstOk(address a, uint256 n) { env e; assert first(e, a, n) == 7; }
rule firstBad(address a, uint256 n) { env e; assert first(e, a, n) == 7 && n < 5; }
rule collectOk(address[] f, uint256 v) { env e; mathint k = collected(); collect(e, f, v); assert v == 0 => collected() == k; }
rule collectBad(address[] f, uint256 v) { env e; mathint k = collected(); collect(e, f, v); assert v == 1 => collected() < k + 5; }
rule sharesOk(address[] w) { env e; assert w.length == 0 => shares(e, w) == 0; }
rule sharesBad(address[] w) { env e; assert shares(e, w) != 5; }
