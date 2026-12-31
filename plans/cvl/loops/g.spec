methods { function writes() external returns (uint256) envfree; function insync() external returns (bool) envfree;
  function cell(uint256) external returns (uint256) envfree; function gCell(uint256) external returns (uint256) envfree; }
rule writesOk(uint256 n) { env e; require writes() == 0; hooked(e, n); assert writes() == n; }
rule writesBad(uint256 n) { env e; require writes() == 0; hooked(e, n); assert writes() != 5; }
rule syncOk(uint256 n) { env e; require insync(); hooked(e, n); assert insync(); }
rule mirrorOk(uint256 n, uint256 v, uint256 k) { env e; require cell(k) == gCell(k); fill(e, n, v); assert cell(k) == gCell(k); }
rule mirrorBad(uint256 n, uint256 v, uint256 k) { env e; require cell(k) == gCell(k); fill(e, n, v); assert gCell(k) != v || k != 4; }
