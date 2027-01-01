rule usedOk(uint256 n) { env e; require n <= 3; uint256 r = used(e, n, 2); assert r == 700; }
rule usedBad(uint256 n) { env e; require n <= 3; uint256 r = used(e, n, 2); assert r == 707; }
rule usedAnyOk(uint256 n, uint256 k) { env e; require n <= 3; uint256 r = used(e, n, k); assert r == 700 || r == 0; }
rule usedAnyBad(uint256 n, uint256 k) { env e; require n <= 3; uint256 r = used(e, n, k); assert r == 0; }
