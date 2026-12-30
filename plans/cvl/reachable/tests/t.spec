methods { function getBack() external returns (bool) envfree; function getSame() external returns (bool) envfree; function getJump() external returns (bool) envfree; function getOdd() external returns (bool) envfree; function getTwo() external returns (bool) envfree; function getArgDiff() external returns (bool) envfree; function getX() external returns (uint) envfree; }
invariant timeback() !getBack();
invariant timesame() !getSame();
invariant blockjump() !getJump();
invariant oddsender() !getOdd();
invariant onesender() !getTwo();
invariant onearg() !getArgDiff();
invariant limtrue() getX() < 5;
invariant limfalse() getX() < 4;
