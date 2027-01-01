rule dirtyOk(uint256 n) { env e; uint256 r = dirty(e, n); assert r == 5; }
rule dirtyBad(uint256 n) { env e; uint256 r = dirty(e, n); assert r == 12; }
rule sourceOk(uint256 n, uint256 x) { env e; uint256 r = source(e, n, x); assert r == x; }
rule sourceBad(uint256 n, uint256 x) { env e; uint256 r = source(e, n, x); assert r == 0; }
rule writtenOk(uint256 m, uint256 n) { env e; uint256 r = written(e, m, n); assert m > 1 => r == 3; }
rule writtenBad(uint256 m, uint256 n) { env e; uint256 r = written(e, m, n); assert r == 0; }
rule writtenBad2(uint256 m, uint256 n) { env e; uint256 r = written(e, m, n); assert r == 3; }
rule eitherOk(bool c, uint256 n) { env e; uint256 r = either(e, c, n); assert r == (c ? 4 : 0); }
rule eitherBad(bool c, uint256 n) { env e; uint256 r = either(e, c, n); assert r == 0; }
rule eitherBad2(bool c, uint256 n) { env e; uint256 r = either(e, c, n); assert r == 4; }
rule laterOk(uint256[] x) { env e; uint256 r = later(e, x); assert r == 3; }
rule laterBad(uint256[] x) { env e; uint256 r = later(e, x); assert r == 0; }
rule usedOk(uint256 n) { env e; uint256 r = used(e, n, 2); assert r == 700; }
rule usedBad(uint256 n) { env e; uint256 r = used(e, n, 2); assert r == 707; }
rule usedAnyOk(uint256 n, uint256 k) { env e; uint256 r = used(e, n, k); assert r == 700 || r == 0; }
rule usedAnyBad(uint256 n, uint256 k) { env e; uint256 r = used(e, n, k); assert r == 0; }
