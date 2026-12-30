rule callsKeep(address o, uint256 n) { env e; mathint t = currentContract.total; calls(e, o, n); assert currentContract.total == t; }
rule sendsKeep(address o, uint256 n) { env e; mathint t = currentContract.total; sends(e, o, n); assert currentContract.total == t; }
rule aroundGrows(address o, uint256 n) { env e; mathint t = currentContract.total; around(e, o, n); assert currentContract.total >= t; }
