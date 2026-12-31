ghost mapping(mathint => mathint) lo; ghost mapping(mathint => mathint) hi { axiom forall mathint k. lo[k] <= hi[k]; }
hook Sstore currentContract.up uint256 v { hi[7] = hi[7] + 1; lo[7] = lo[7] + 1; }
hook Sstore currentContract.down uint256 v { lo[7] = lo[7] - 1; hi[7] = hi[7] - 1; }
rule axMapUpBad(uint256 n) { env e; require lo[7] == 0 && hi[7] == 0; goUp(e, n); assert n < 3; }
rule axMapDownBad(uint256 n) { env e; require lo[7] == 0 && hi[7] == 0; goDown(e, n); assert n < 3; }
