//#Unknown
//#Result: overapproximation of the loop cut at its invariants
program Core;

// The loop sets x only on its way out by `exit`. The cut must forget x as well: if it kept x == 0, it would prove
// the false assertion `after`. Executing the loop gives a real violation (UNSAFE, .testignore).
// strata verify: [after] unknown.
procedure P(n : int)
spec {
  requires int.gt(n, 5);
}
{
  var i : int := 0;
  var x : int := 0;
  done: {
    while (int.lt(i, n))
      invariant [i_nonneg]: int.ge(i, 0)
    {
      if (i == 5) {
        x := 1;
        exit done;
      }
      i := int.add(i, 1);
    }
  }
  assert [after]: x == 0;
};
