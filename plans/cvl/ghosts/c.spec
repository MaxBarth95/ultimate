methods { function bal(address) external returns (uint) envfree; function total() external returns (uint) envfree; }
ghost mapping(address => mathint) seen { init_state axiom forall address a. seen[a] == 0; }
hook Sstore bal[KEY address a] uint v (uint old) { seen[a] = v; }
rule canAdd { env e; uint a; mathint b = total(); add(e, a); satisfy total() == b + 7; }
rule cannotShrink { env e; uint a; mathint b = total(); add(e, a); satisfy total() < b; }
rule mixed { env e; uint a; add(e, a); assert total() >= a; satisfy bal(e.msg.sender) > 3; }
invariant mirror(address a) seen[a] == bal(a);
rule others { env e; uint a; require forall address x. seen[x] <= 10; address y; require y != e.msg.sender; add(e, a); assert seen[y] <= 10; }
rule othersWrong { env e; uint a; require forall address x. seen[x] <= 10; address y; add(e, a); assert seen[y] <= 10; }
