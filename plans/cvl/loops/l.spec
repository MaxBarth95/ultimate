methods {
    function total() external returns (uint256) envfree;
    function other() external returns (uint256) envfree;
    function marks(uint256) external returns (uint256) envfree;
    function count(uint256) external returns (uint256) envfree;
    function twoSteps(uint256) external returns (uint256, uint256) envfree;
    function skip(uint256) external returns (uint256) envfree;
    function stop(uint256) external returns (uint256) envfree;
    function nested(uint256, uint256) external returns (uint256) envfree;
    function store(uint256) external envfree;
    function mark(uint256) external envfree;
    function fail(uint256) external envfree;
    function twice(uint256, uint256) external returns (uint256) envfree;
    function fixedCount() external returns (uint256) envfree;
}

// names end in Ok (correct) or Bad (incorrect); the bugs need more iterations than Certora's default of 1
rule countOk(uint256 n) { assert count(n) == n; }
rule countBad(uint256 n) { assert count(n) != 5; }
rule twoStepsOk(uint256 n) { uint256 x; uint256 y; x, y = twoSteps(n); assert x == y; }
rule twoStepsBad(uint256 n) { uint256 x; uint256 y; x, y = twoSteps(n); assert x + y != 6; }
rule skipOk(uint256 n) { assert skip(n) <= n; }
rule skipBad(uint256 n) { assert skip(n) == n; }
rule stopOk(uint256 n) { assert stop(n) <= 7; }
rule stopBad(uint256 n) { assert stop(n) < 7; }
rule nestedOk(uint256 n, uint256 m) { assert nested(n, m) >= n; }
rule nestedBad(uint256 n, uint256 m) { assert nested(n, m) != 6; }
rule storeOk(uint256 n) { mathint t = total(); store(n); assert total() == t + n; }
rule storeBad(uint256 n) { mathint t = total(); store(n); assert total() != t + 4; }
rule storeOtherOk(uint256 n) { mathint o = other(); store(n); assert other() == o; }
rule storeTwiceOk(uint256 n, uint256 m) { mathint t = total(); store(n); store(m); assert total() == t + n + m; }
rule storeTwiceBad(uint256 n, uint256 m) { mathint t = total(); store(n); store(m); assert total() != t + 5; }
rule markOk(uint256 n, uint256 k) { mathint v = marks(k); mark(n); assert marks(k) == v || marks(k) == 5; }
rule markBad(uint256 n) { require marks(3) == 0; mark(n); assert marks(3) == 0; }
rule failOk(uint256 n) { fail@withrevert(n); assert n > 7 => lastReverted; }
rule failBad(uint256 n) { fail@withrevert(n); assert !lastReverted; }
rule twiceOk(uint256 a, uint256 b) { require a < 1000 && b < 1000; assert twice(a, b) == a + b; }
rule twiceBad(uint256 a, uint256 b) { require a < 1000 && b < 1000; assert twice(a, b) != 5; }
rule fixedOk() { assert fixedCount() == 10; }
rule fixedBad() { assert fixedCount() == 8; }
