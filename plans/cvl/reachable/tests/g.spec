methods { function getX() external returns (uint) envfree; function getSeen() external returns (uint) envfree; function getBal(address) external returns (uint) envfree; }
ghost uint cnt { init_state axiom cnt == 0; }
hook Sstore seen uint v { cnt = require_uint256(cnt + 1); }
invariant xsmall() getX() <= 5;
invariant seenzero() getSeen() == 0;
invariant cntone() cnt <= 1;
