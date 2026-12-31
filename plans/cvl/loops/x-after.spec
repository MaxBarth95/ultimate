methods { function c() external returns (uint256) envfree; function m(uint256) external returns (uint256) envfree; function up(uint256) external envfree; function down(uint256) external envfree; function set(uint256) external envfree; function cell(uint256) external envfree; function local(uint256) external returns (uint256) envfree; }
// a condition after the loop holds for its last round only
rule upReqBad(uint256 n) { require c() == 0; up(n); require c() == 5; assert false; }
rule upReqGeBad(uint256 n) { require c() == 0; up(n); require c() >= 5; assert n < 5; }
rule upReqOk(uint256 n) { require c() == 0; up(n); require c() >= 5; assert n >= 5; }
rule downReqBad(uint256 n) { require c() == 9; down(n); require c() <= 4; assert false; }
rule setReqBad(uint256 n) { set(n); require c() == 4; assert n > 5; }
rule cellReqBad(uint256 n) { require m(7) == 0; cell(n); require m(7) >= 4; assert false; }
rule localReqBad(uint256 n) { uint256 r = local(n); require r >= 8; assert n != 5; }
rule upIfBad(uint256 n) { require c() == 0; up(n); if (c() > 4) { assert n != 6; } assert true; }
rule upTwoBad(uint256 n) { require c() == 0; up(n); assert c() < 100; assert c() != 4; }
