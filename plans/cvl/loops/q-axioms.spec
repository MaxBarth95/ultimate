methods { function up() external returns (uint256) envfree; }
ghost mathint aa; ghost mathint zz { axiom aa <= zz; }
hook Sstore currentContract.up uint256 v { zz = zz + 1; aa = aa + 1; }
hook Sstore currentContract.down uint256 v { aa = aa - 1; zz = zz - 1; }
rule axUpBad(uint256 n) { env e; require aa == 0 && zz == 0; goUp(e, n); assert zz < 3; }
rule axUpReachBad(uint256 n) { env e; require aa == 0 && zz == 0; goUp(e, n); assert n < 3; }
rule axDownBad(uint256 n) { env e; require aa == 0 && zz == 0; goDown(e, n); assert aa > -3; }
rule axOk(uint256 n) { env e; require aa == 0 && zz == 0; goUp(e, n); assert aa <= zz; }
