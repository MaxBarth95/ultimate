//#Unsafe
program Core;

// Wrong twin of fnquant_ackermann: two distinct arguments may give different values. Ultimate
// gets `forall b1, b2 : int :: (x == y ==> b1 == b2) ==> b1 == b2`, whose counterexample
// (x != y, b1 != b2) is the function that maps x to b1 and y to b2.
//#Result: assertion two can be violated
// strata verify: [two] unknown. Differs: Strata reports a model with a function quantifier as
// unknown; the counterexample is real.
procedure P(x : int, y : int) {
  assert [two]: forall f : int -> int :: f(x) == f(y);
};
