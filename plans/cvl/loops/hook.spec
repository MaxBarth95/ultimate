methods { function count(uint256) external returns (uint256) envfree; }
ghost mathint writes { init_state axiom writes == 0; }
hook Sstore total uint256 v (uint256 old) { writes = writes + 1; }
rule storeBad(uint256 n) { env e; require writes == 0; store(e, n); assert writes != 3; }
rule countOk(uint256 n) { assert count(n) == n; }
