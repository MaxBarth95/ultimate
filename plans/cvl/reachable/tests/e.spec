methods { function getX() external returns (uint) envfree; function getTotal() external returns (uint) envfree; function getBal(address) external returns (uint) envfree; }
invariant ether() nativeBalances[currentContract] >= getTotal();
invariant share(address a) getTotal() >= getBal(a);
