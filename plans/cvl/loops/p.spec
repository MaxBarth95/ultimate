methods { function balOf(address) external returns (uint256) envfree; function sent() external returns (uint256) envfree; function other() external returns (uint256) envfree; }
rule payOneOk(address to, uint256 n) { env e; mathint b = balOf(currentContract); payOne(e, to, n); assert balOf(currentContract) == b - n; }
rule payOneBad(address to, uint256 n) { env e; mathint b = balOf(currentContract); payOne(e, to, n); assert balOf(currentContract) != b - 5; }
rule payAllOk(address[] to, uint256[] v) { env e; mathint b = balOf(currentContract); mathint s = sent(); payAll(e, to, v); assert balOf(currentContract) + sent() == b + s; }
rule payAllBad(address[] to, uint256[] v) { env e; mathint b = balOf(currentContract); mathint s = sent(); payAll(e, to, v); assert balOf(currentContract) != b - 5 || sent() == s; }
rule askOk(uint256 n) { env e; mathint o = other(); ask(e, n); assert other() >= o; }
rule askBad(uint256 n) { env e; ask(e, n); assert other() != 77; }
rule differsBad(uint256 n) { env e; bool two = differs(e, n); assert !two; }
