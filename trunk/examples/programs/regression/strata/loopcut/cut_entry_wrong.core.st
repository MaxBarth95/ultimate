//#Unsafe
//#Result: loop invariant i_small can be violated
program Core;

// The invariant does not hold on entry to the loop. That is a real violation, also with the loop cut at its
// invariants: the assertion on entry comes before the cut.
// strata verify: [i_small] fails (entry).
procedure P(n : int)
spec {
  requires int.ge(n, 0);
}
{
  var i : int := 1;
  while (int.lt(i, n))
    invariant [i_small]: int.le(i, 0)
  {
    i := int.add(i, 1);
  }
};
