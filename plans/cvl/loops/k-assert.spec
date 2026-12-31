// an assert in a hook in a loop
hook Sstore total uint256 v { assert v < 4; }
hook Sstore d uint256 v { assert v >= 0; }
rule assertBad(uint256 n) { env e; store(e, n); assert true; }
rule assertOk(uint256 n, uint256 k) { env e; stop(e, n, k); assert true; }
