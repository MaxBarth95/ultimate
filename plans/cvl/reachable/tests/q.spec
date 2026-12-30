methods { function getN() external returns (uint) envfree; function getAl(address, address) external returns (uint) envfree; }
invariant nested(address a, address b) getAl(a, b) <= 5;
invariant nestedbad(address a, address b) getAl(a, b) <= 4;
invariant etherout() nativeBalances[currentContract] >= 10;
invariant manyeven() getN() < 1000;
