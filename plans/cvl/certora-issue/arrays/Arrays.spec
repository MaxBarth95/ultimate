methods { function last() external returns (uint256) envfree; }

// All five rules are false: take an array of length 5.

rule structsFalse(Arrays.P[] xs) { env e; structs(e, xs); assert xs.length != 5; }
rule stringsFalse(string[] xs)   { env e; strings(e, xs); assert xs.length != 5; }

// Controls: an array of words, and the same functions with calldataarg.
rule wordsControl(uint256[] xs)        { env e; words(e, xs); assert xs.length != 5; }
rule structsRawControl(calldataarg a)  { env e; structs(e, a); assert last() != 5; }
rule stringsRawControl(calldataarg a)  { env e; strings(e, a); assert last() != 5; }
