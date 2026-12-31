// The ghosts: a hook on the storage of the called contract, and what an unknown call may do to them.
using Token as t;
methods { function Token.calls() external returns (uint256) envfree; }
ghost mathint total;
ghost mathint other;
persistent ghost mathint kept;
ghost mapping(uint256 => mathint) spots;
hook Sstore t.calls uint256 v (uint256 was) { total = total + v - was; kept = kept + v - was; spots[1] = spots[1] + 1; }
rule sumOk(uint256 n) { env e; mathint s = total; mathint c = t.calls(); tick(e, n); assert total - s == t.calls() - c && total - s == n; }
rule sumBad(uint256 n) { env e; mathint s = total; tick(e, n); assert total < s + 5; }
rule undoneOk(uint256 n) { env e; mathint s = total; tries(e, n); assert total == s + n; }
rule keptOk(uint256 n) { env e; mathint s = kept; tries(e, n); assert kept == s + 2 * n; }
rule keptBad(uint256 n) { env e; mathint s = kept; tries(e, n); assert kept == s + n; }
rule otherOk(uint256 n) { env e; mathint f = other; tick(e, n); assert other == f; }
rule atOk(uint256 n) { env e; mathint s = spots[1]; mathint z = spots[2]; tries(e, n); assert spots[1] == s + n && spots[2] == z; }
rule atBad(uint256 n) { env e; mathint s = spots[1]; tries(e, n); assert spots[1] < s + 5; }
