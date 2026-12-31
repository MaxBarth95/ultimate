methods {
  function seen(uint256) external returns (bool) envfree;
  function seenDyn(uint256) external returns (bool) envfree;
  function seenFix(uint256) external returns (bool) envfree;
  function twice(uint256) external returns (bool) envfree;
}
rule seenBad(uint256 n) { assert !seen(n); }
rule seenDynBad(uint256 n) { assert !seenDyn(n); }
rule seenFixBad(uint256 n) { assert !seenFix(n); }
rule twiceBad(uint256 n) { assert !twice(n); }
