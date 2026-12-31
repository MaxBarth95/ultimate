methods {
  function dynArray(uint256) external returns (uint256) envfree;
  function dynFixed(uint256) external returns (uint256) envfree;
  function fixArray(uint256) external returns (uint256) envfree;
  function fixFixed(uint256) external returns (uint256) envfree;
  function field(uint256) external returns (uint256) envfree;
  function addUp(uint256) external returns (uint256) envfree;
  function readIn(uint256) external returns (uint256) envfree;
}
rule dynArrayBad(uint256 n) { assert dynArray(n) == 9; }
rule dynFixedBad(uint256 n) { assert dynFixed(n) == 9; }
rule fixArrayBad(uint256 n) { assert fixArray(n) == 9; }
rule fixFixedBad(uint256 n) { assert fixFixed(n) == 9; }
rule fieldBad(uint256 n) { assert field(n) == 9; }
rule addUpBad(uint256 n) { assert addUp(n) == 9; }
rule readInBad(uint256 n) { assert readIn(n) == 9; }
