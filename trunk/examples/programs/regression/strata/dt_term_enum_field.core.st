//#Safe
program Core;

// A constructor equality with a field of an enumeration type (datatype-terms.md): `MkP(v, Red()) == t` is written
// `P..isMkP(t) && P..x(t) == v && P..c(t) == Red`; the facts of `t` say that `P..c(t)` is `Red` or `Green`, so one of
// the two assumptions is false. The step-15 plugin got SAFE too: the guard holds for v == P..x(t) through the facts of
// `t` itself. This test checks the rewrite for an enumeration field.
// strata verify: [unreach] times out with cvc5; it holds, since t == MkP(P..x(t), P..c(t)).
datatype Col { Red(), Green() };
datatype P { MkP(x : int, c : Col) };

procedure E(t : P)
{
  assume forall v : int :: !(MkP(v, Red()) == t);
  assume forall v : int :: !(MkP(v, Green()) == t);
  assert [unreach]: false;
};
