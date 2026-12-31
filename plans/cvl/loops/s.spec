methods { function getPrice(uint256) external returns (uint256) envfree; function getOld(uint256) external returns (uint256) envfree;
  function getLen() external returns (uint256) envfree; function getOldLen() external returns (uint256) envfree; }
rule sumOk(uint256 n) { env e; mathint r = sum(e, n); assert r >= n; }
rule sumBad(uint256 n) { env e; mathint r = sum(e, n); assert r > n; }
rule countOk(uint256 n) { env e; mathint r = count(e, n); assert r == n; }
rule countBad(uint256 n) { env e; mathint r = count(e, n); assert r != 5; }
rule zeroesBad(uint256 n, uint256 k) { env e; bool all = zeroes(e, n, k); assert all; }
rule movesBad(uint256 n) { env e; bool two = moves(e, n); assert !two; }
rule removeOk(uint256 k, uint256 i) { env e; require getLen() == getOldLen(); mathint l = getLen();
  require i < l - 1 => getPrice(i) <= getPrice(require_uint256(i + 1)); remove(e, k);
  mathint m = getLen(); assert i < m - 1 => getPrice(i) <= getPrice(require_uint256(i + 1)); }
rule removeBad(uint256 k, uint256 i) { env e; require getLen() == getOldLen(); mathint l = getLen();
  require i < l - 1 => getPrice(i) <= getPrice(require_uint256(i + 1)); remove(e, k);
  assert i < l - 1 => getPrice(i) <= getPrice(require_uint256(i + 1)) && getPrice(i) != 7; }
