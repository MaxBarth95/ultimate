//#Unsafe
//#Result: assertion reset can be violated
//#NotInResult: overapproximation
program Core;

// The assertion after the loop fails when the loop is not entered (n == 0). That path passes no havoc, so the
// counterexample is real, also with the loop cut.
// strata verify: [reset] unknown (Strata reports any failure after a cut loop as unknown).
procedure P(n : int)
spec {
  requires int.ge(n, 0);
}
{
  var i : int := 0;
  var x : int := 1;
  while (int.lt(i, n))
    invariant [i_nonneg]: int.ge(i, 0)
    invariant [x_zero_inside]: int.gt(i, 0) ==> x == 0
  {
    x := 0;
    i := int.add(i, 1);
  }
  assert [reset]: x == 0;
};
