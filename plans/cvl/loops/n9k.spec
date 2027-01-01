rule fillOk(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = fill(e, m, n); assert n > 0 => r == 1; }
rule fillBad(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = fill(e, m, n); assert r == 0; }
rule untouchedOk(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = untouched(e, m, n); assert r == 0; }
rule untouchedBad(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = untouched(e, m, n); assert n != 3; }
rule copyOk(uint256[] x) { env e; require x.length <= 3; uint256 r = copy(e, x); assert r == x[0]; }
rule copyBad(uint256[] x) { env e; require x.length <= 3; uint256 r = copy(e, x); assert r == 0; }
rule twoOk(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = two(e, m, n); assert r == 7; }
rule twoBad(uint256 m, uint256 n) { env e; require m <= 3; require n <= 3; uint256 r = two(e, m, n); assert r != 7; }
rule innerOk(uint256 n) { env e; require n <= 3; uint256 r = inner(e, n); assert r == 0; }
rule innerBad(uint256 n) { env e; require n <= 3; uint256 r = inner(e, n); assert r == 0 => n != 2; }
rule bytOk(uint256 n) { env e; require n <= 3; bytes1 r = byt(e, n); assert r == to_bytes1(0); }
rule structsBad(uint256 n) { env e; require n <= 3; uint256 r = structs(e, n); assert r == 0; }
rule realOk(uint256[3] x, uint256 n) { env e; require n <= 3; uint256 r = real(e, x, n); assert r == x[0]; }
rule realBad(uint256[3] x, uint256 n) { env e; require n <= 3; uint256 r = real(e, x, n); assert r == 0; }
rule realDynOk(uint256[] x, uint256 n) { env e; require x.length <= 3; require n <= 3; uint256 r = realDyn(e, x, n); assert r == 0; }
