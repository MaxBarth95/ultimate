//#Unsafe
program Core;

// Wrong twin of dt_term_enum_field: every `t` whose field `c` is `Green` satisfies the assumption.
//#Result: assertion unreach can be violated
// strata verify: [unreach] times out with cvc5; the violation is real, e.g. with t == MkP(0, Green()).
datatype Col { Red(), Green() };
datatype P { MkP(x : int, c : Col) };

procedure E(t : P)
{
  assume forall v : int :: !(MkP(v, Red()) == t);
  assert [unreach]: false;
};
