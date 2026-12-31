methods { function total() external returns (uint256) envfree; }

ghost mathint seen { init_state axiom seen == 0; }
ghost mathint writes;
hook Sstore currentContract.total uint256 v { seen = v; writes = writes + 1; }
hook Sload uint256 v currentContract.total { require seen == v; }

rule richOk(uint256 n, uint256 limit) { env e; assert rich(e, n, limit) <= n; }
rule richBad(uint256 n, uint256 limit) { env e; assert rich(e, n, limit) != 4; }
rule mineOk(uint256 n) { env e; assert mine(e, n, e.msg.sender) == n; }
rule mineBad(uint256 n, address a) { env e; assert mine(e, n, a) != 4; }
// the hook after the loop runs once, with the result of all rounds
rule countOk(uint256 v) { env e; require writes == 0; uint256 r = count(e, v); assert seen == r && writes == 1; }
rule countBad(uint256 v) { env e; count(e, v); assert seen != 4; }
rule payOk(address[] who, uint256 v) { env e; require writes == 0; pay(e, who, v); assert writes == 0; }
// must not be proved: the hook runs once per round. 2 rounds are more than are unrolled, so "unknown" is the best answer
rule hookedOk(uint256 n) { env e; require writes == 0; hooked(e, n); assert writes == n; }
rule hookedBad(uint256 n) { env e; require writes == 0; hooked(e, n); assert writes == 0; }
