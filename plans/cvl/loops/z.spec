methods { function afterRead(uint256, uint256) external returns (uint256) envfree; function afterReadDyn(uint256, uint256) external returns (uint256) envfree; function before(uint256, uint256) external returns (uint256) envfree; }
rule afterReadBad(uint256 n, uint256 k) { assert afterRead(n, k) == 9; }
rule afterReadDynBad(uint256 n, uint256 k) { assert afterReadDyn(n, k) == 0; }
rule beforeBad(uint256 n, uint256 k) { assert before(n, k) == 9; }
