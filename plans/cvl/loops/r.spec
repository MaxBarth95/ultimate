using Token as t;
methods {
    function best() external returns (uint256) envfree;
    function seen() external returns (uint256) envfree;
    function Token.balanceOf(address) external returns (uint256) envfree;
    function Token.calls() external returns (uint256) envfree;
    function Token.limit() external returns (uint256) envfree;
}
rule payOk(address to, uint256 n) { env e; require to != currentContract; mathint b = t.balanceOf(currentContract); pay(e, to, n); assert t.balanceOf(currentContract) == b - n; }
rule payBad(address to, uint256 n) { env e; mathint b = t.balanceOf(currentContract); pay(e, to, n); assert n < 5 || t.balanceOf(currentContract) == b; }
rule tickOk(uint256 n) { env e; mathint c = t.calls(); mathint l = t.limit(); tick(e, n); assert t.calls() == c + n && t.limit() == l; }
rule tickBad(uint256 n) { env e; mathint c = t.calls(); tick(e, n); assert t.calls() < c + 5; }
rule dirtyOk(uint256 n) { env e; assert dirty(e, n) == 0; }
rule dirtyBad(uint256 n) { env e; dirty(e, n); assert n < 5; }
// Certora assumes that the unknown receiver may also send ether back
rule sendExact(address to, uint256 n) { env e; require to != currentContract && e.msg.sender != currentContract; mathint b = nativeBalances[currentContract]; send(e, to, n); assert nativeBalances[currentContract] == b - n; }
rule sendOk(address to, uint256 n) { env e; require to != currentContract && e.msg.sender != currentContract; mathint b = nativeBalances[currentContract]; send(e, to, n); assert nativeBalances[currentContract] >= b - n; }
rule sendBad(address to, uint256 n) { env e; require to != currentContract; mathint b = nativeBalances[currentContract]; send(e, to, n); assert nativeBalances[currentContract] > b - 5; }
rule askOk(address o, uint256 n) { env e; mathint b = best(); ask(e, o, n); assert best() >= b; }
rule askBad(address o, uint256 n) { env e; mathint b = best(); ask(e, o, n); assert best() == b; }
rule differBad(address o, uint256 n) { env e; assert !differ(e, o, n); }
rule triesOk(uint256 n) { env e; mathint c = t.calls(); tries(e, n); assert t.calls() == c + n; }
rule triesBad(uint256 n) { env e; mathint c = t.calls(); tries(e, n); assert t.calls() == c; }
rule lowOk(uint256 n) { env e; mathint c = t.calls(); mathint f = low(e, n); assert t.calls() == c && f == n; }
rule lowBad(uint256 n) { env e; assert low(e, n) < 5; }
rule nestedOk(uint256 n, uint256 m) { env e; mathint c = t.calls(); nested(e, n, m); assert t.calls() >= c; }
rule nestedBad(uint256 n, uint256 m) { env e; mathint c = t.calls(); nested(e, n, m); assert t.calls() < c + 4; }
rule innerOk(uint256 n, uint256 m) { env e; mathint c = t.calls(); inner(e, n, m); assert t.calls() >= c; }
rule innerBad(uint256 n, uint256 m) { env e; mathint c = t.calls(); inner(e, n, m); assert t.calls() < c + 4; }
rule aroundOk(uint256 n) { env e; mathint c = t.calls(); around(e, n); assert t.calls() == c + n + 2; }
rule aroundBad(uint256 n) { env e; mathint c = t.calls(); around(e, n); assert t.calls() == c + 2; }
rule ownOk(address o, uint256 n) { env e; mathint s = seen(); own(e, o, n); assert seen() == s || seen() <= 1; }
rule ownBad(address o, uint256 n) { env e; require seen() == 0; own(e, o, n); assert seen() == 0; }
rule makeUnrolled(uint256 n) { env e; mathint c = t.calls(); make(e, n); assert t.calls() == c; }
