//#Unknown
//#Result: overapproximation of the loop cut at its invariants
program Core;

// Nested loops, both cut. The inner invariant fails on entry to the inner loop, a real violation (UNSAFE when the
// loops are executed, .testignore). With the loops cut, its counterexample passes the cut of the outer loop, so it
// is reported as unknown.
// strata verify: [inner] unknown (entry).
procedure P(n : int)
spec {
  requires int.gt(n, 0);
}
{
  var i : int := 0;
  var j : int;
  while (int.lt(i, n))
    invariant [outer]: int.ge(i, 0)
  {
    j := 1;
    while (int.lt(j, 3))
      invariant [inner]: j == 0
    {
      j := int.add(j, 1);
    }
    i := int.add(i, 1);
  }
};
