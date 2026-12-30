methods {
    function total() external returns (uint256) envfree;
    function paid(address) external returns (uint256) envfree;
    function byTwo(uint256) external returns (uint256) envfree;
    function down(uint256) external returns (uint256) envfree;
    function shrink(uint256) external returns (uint256) envfree;
    function wraps(uint8) external returns (uint256) envfree;
    function doWhile(uint256) external returns (uint256) envfree;
    function sum(uint256[]) external envfree;
    function sumMemory(uint256[]) external envfree;
    function sumList() external envfree;
    function pay(address[], uint256) external envfree;
    function find(uint256[], uint256) external returns (bool) envfree;
    function fill(uint256) external returns (uint256) envfree;
    function swap(uint256) external returns (uint256, uint256) envfree;
}

rule byTwoOk(uint256 n) { assert byTwo(n) >= n; }
rule byTwoBad(uint256 n) { assert byTwo(n) == n; }
rule byTwoLateBad(uint256 n) { require n > 4; assert byTwo(n) == n; }
rule downOk(uint256 n) { assert down(n) <= 3; }
rule downBad(uint256 n) { require n > 9; assert down(n) != 2; }
rule shrinkOk(uint256 n) { assert shrink(n) <= n; }
rule shrinkBad(uint256 n) { assert shrink(n) != 3; }
rule wrapsBad(uint8 n) { assert wraps(n) < 8; }
rule doWhileOk(uint256 n) { assert doWhile(n) >= 1; }
rule doWhileBad(uint256 n) { assert doWhile(n) != 4; }
rule sumOk(uint256[] xs) { mathint t = total(); sum(xs); assert total() >= t; }
rule sumBad(uint256[] xs) { require total() == 0 && xs.length == 3; sum(xs); assert total() != 6; }
rule sumMemoryOk(uint256[] xs) { mathint t = total(); sumMemory(xs); assert total() >= t; }
rule sumListOk() { mathint t = total(); sumList(); assert total() >= t; }
rule sumListBad() { mathint t = total(); sumList(); assert total() != t + 7; }
rule payOk(address[] who, uint256 v, address a) { mathint p = paid(a); pay(who, v); assert paid(a) >= p; }
rule payBad(address[] who, uint256 v, address a) { require v > 0; mathint p = paid(a); pay(who, v); assert paid(a) < p + 3 * v; }
rule findOk(uint256[] xs, uint256 x) { require xs.length == 0; assert !find(xs, x); }
rule findBad(uint256[] xs, uint256 x) { require xs.length == 4 && xs[0] != x && xs[1] != x && xs[2] != x; assert !find(xs, x); }
rule fillBad(uint256 n) { assert fill(n) != 5; }
rule swapOk(uint256 n) { uint256 a; uint256 b; a, b = swap(n); assert a != b; }
rule swapBad(uint256 n) { require n > 2; uint256 a; uint256 b; a, b = swap(n); assert a == 1; }
