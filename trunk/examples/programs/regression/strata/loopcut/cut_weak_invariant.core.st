//#Unknown
//#Result: overapproximation of the loop cut at its invariants
program Core;

// The invariant holds but is too weak for the assertion after the loop. With the loop cut, the counterexample
// passes the cut, so it is reported as unknown, not as a violation. Executing the loop proves the program SAFE
// (.testignore).
// strata verify: [after] unknown.
procedure P()
{
  var i : int := 0;
  while (int.lt(i, 10))
    invariant [i_nonneg]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
  assert [after]: i == 10;
};
