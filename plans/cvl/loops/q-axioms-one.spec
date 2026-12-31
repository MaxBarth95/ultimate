ghost mathint one { axiom one >= 0; } ghost mathint cap; ghost mathint cnt { axiom cnt <= cap; }
hook Sstore currentContract.up uint256 v { one = one + 1; }
hook Sstore currentContract.down uint256 v { cnt = cnt + 1; }
rule axOneBad(uint256 n) { env e; require one == 0; goUp(e, n); assert one < 3; }
rule axOneOk(uint256 n) { env e; goUp(e, n); assert one >= 0; }
rule axCapBad(uint256 n) { env e; require cap == 5 && cnt == 0; goDown(e, n); assert n < 3; }
rule axCapOk(uint256 n) { env e; require cap == 5 && cnt == 0; goDown(e, n); assert n <= 5; }
