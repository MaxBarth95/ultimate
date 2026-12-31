rule mulBad(uint256 n) { env e; assert mul(e, n) != 27; }
rule mulVarBad(uint256 n) { env e; assert mulVar(e, n, 2) != 8; }
rule subBad(uint256 n) { env e; assert sub(e, n, 9) != 3; }
rule smallBad(uint256 n) { env e; assert small(e, n) != 150; }
rule signedBad(uint256 n) { env e; assert signed(e, n) > -3; }
rule branchBad(uint256 n) { env e; uint256 a; uint256 b; a, b = branch(e, n); assert b < 2; }
rule ternBad(uint256 n) { env e; assert tern(e, n) != 2; }
rule toggleBad(uint256 n) { env e; assert toggle(e, n) != 2; }
rule delayBad(uint256 n) { env e; assert delay(e, n) == 0; }
rule pushesBad(uint256 n) { env e; pushes(e, n); assert len(e) != 4; }
rule chainBad(uint256 n) { env e; require m(e, 0) == 5 && m(e, 5) == 8 && m(e, 8) == 9; assert chain(e, n) != 9; }
rule packedBad(uint256 n) { env e; assert packed(e, n) != 6; }
rule flagsBad(uint256 n) { env e; assert flags(e, n) != 2; }
rule stopBad(uint256 n) { env e; stop@withrevert(e, n); assert !lastReverted || e.msg.value > 0; }
rule stopOk(uint256 n) { env e; assert stop(e, n) <= 4; }
rule nestedBad(uint256 n) { env e; assert nested(e, n) != 3; }
rule structsBad(uint256 n) { env e; assert structs(e, n) != 2; }
rule maskBad(uint256 n) { env e; assert mask(e, n) != 4; }
rule hashesBad(uint256 n) { env e; assert hashes(e, n) != 2; }
