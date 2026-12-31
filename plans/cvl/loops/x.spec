methods { function c() external returns (uint256) envfree; function m(uint256) external returns (uint256) envfree; function up(uint256) external envfree; function down(uint256) external envfree; function set(uint256) external envfree; function cell(uint256) external envfree; function local(uint256) external returns (uint256) envfree; function mem(uint256, uint256) external returns (uint256) envfree; }
rule upBad(uint256 n) { require c() == 0; up(n); assert c() <= 3; }
rule upOk(uint256 n) { require c() == 0; up(n); assert c() <= n; }
rule upNotBad(uint256 n) { require c() == 0; up(n); assert c() != 4; }
rule downBad(uint256 n) { require c() == 9; down(n); assert c() >= 6; }
rule setBad(uint256 n) { require c() == 0; set(n); assert c() < 4; }
rule cellBad(uint256 n) { require m(7) == 0; cell(n); assert m(7) <= 3; }
rule localBad(uint256 n) { assert local(n) <= 7; }
rule memBad(uint256 n, uint256 k) { assert mem(n, k) <= 2; }
rule memOk(uint256 n, uint256 k) { assert mem(n, k) <= n; }
