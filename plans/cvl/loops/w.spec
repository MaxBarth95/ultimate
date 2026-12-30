methods {
    function plain(uint256) external returns (uint256) envfree;
    function wrongWay(uint256, uint256) external returns (uint256) envfree;
    function equal(uint256, uint256) external returns (uint256) envfree;
    function twice(uint256, uint256) external returns (uint256) envfree;
    function onePath(uint256, uint256, bool) external returns (uint256) envfree;
    function round(uint256, uint256, uint256) external returns (uint256) envfree;
    function below(uint256, uint256) external returns (uint256) envfree;
}
// The functions return 1 if they do not add. The sums are compared as a whole, or Certora simplifies them away.
rule plainBad(uint256 x) { mathint r = plain(x); assert r == x + 1; }
rule wrongWayBad(uint256 x, uint256 n) { mathint r = wrongWay(x, n); assert r == x + 1 || r == 1; }
rule equalBad(uint256 x, uint256 n) { mathint r = equal(x, n); assert r == x + 1 || r == 1; }
rule twiceBad(uint256 x, uint256 n) { mathint r = twice(x, n); assert r == x + 2 || r == 1; }
rule onePathBad(uint256 x, uint256 n, bool b) { mathint r = onePath(x, n, b); assert r == x + 1 || r == 1; }
rule roundBad(uint256 i, uint256 n, uint256 m) { require i == max_uint256 - 2; assert round(i, n, m) != 0; }
rule belowOk(uint256 x, uint256 n) { mathint r = below(x, n); assert r == x + 1 || r == 1; }
