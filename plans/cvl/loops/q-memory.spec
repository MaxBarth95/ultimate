rule growBad(uint256 n) { env e; assert grow(e, n) != 4; }
rule freshBad(uint256 n) { env e; assert fresh(e, n) != 3; }
rule recBad(uint256 n) { env e; assert rec(e, n) != 2; }
rule dataBad(uint256 n) { env e; bytes d; assert data(e, n, d) != 2; }
