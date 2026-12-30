methods { function last() external returns (uint256) envfree; }
rule rWords(uint256[] xs) { env e; words(e, xs); assert xs.length != 5; }
rule rAddrs(address[] xs) { env e; addrs(e, xs); assert xs.length != 5; }
rule rStructs(A.P[] xs) { env e; structs(e, xs); assert xs.length != 5; }
rule rStrs(string[] xs) { env e; strs(e, xs); assert xs.length != 5; }
rule rOne(string xs) { env e; one(e, xs); assert xs.length != 5; }
rule rRaw(calldataarg a) { env e; words(e, a); assert last() != 5; }
rule rRawStructs(calldataarg a) { env e; structs(e, a); assert last() != 5; }
