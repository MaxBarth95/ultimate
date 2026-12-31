// loops are unrolled if the spec has a sum over a ghost
ghost mapping(uint256 => mathint) copy;
hook Sstore a[INDEX uint256 i] uint256 v { copy[i] = v; }
rule fillBad(uint256 n, uint256 v) { env e; fill(e, n, v); assert (sum uint256 i. copy[i]) != 3; }
