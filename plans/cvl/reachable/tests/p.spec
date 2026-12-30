methods { function getX() external returns (uint) envfree; function getY() external returns (uint) envfree; function getN() external returns (uint) envfree; function getAl(address, address) external returns (uint) envfree; }
invariant presset() getX() <= 2 { preserved set(uint v) with (env e) { require v <= 2; } }
invariant nopres() getX() <= 2;
invariant presfall() getY() <= 2 { preserved fallback() with (env e) { require e.msg.value <= 2; } }
invariant nopresfall() getY() <= 2;
