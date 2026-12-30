methods { function getX() external returns (uint) envfree; function getM(address) external returns (uint) envfree; }
invariant msmall(address a) getM(a) <= 5;
invariant xsmall() getX() <= 7;
invariant xno7() getX() != 7;
