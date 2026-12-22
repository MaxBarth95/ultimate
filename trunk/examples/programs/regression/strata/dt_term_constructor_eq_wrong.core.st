//#Unsafe
program Core;

// Wrong twin of dt_term_constructor_eq: every `p` whose `y` is not 0 satisfies the assumption.
//#Result: assertion unreach can be violated
// strata verify: [unreach] times out with cvc5 (unknown with z3); the violation is real, e.g. with
// p == MkPoint(0, 1).
datatype Point { MkPoint(x : int, y : int) };

procedure R(p : Point) {
  assume forall v : int :: !(MkPoint(v, 0) == p);
  assert [unreach]: false;
};
