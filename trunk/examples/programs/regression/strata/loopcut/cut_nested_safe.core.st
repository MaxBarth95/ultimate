//#Safe
program Core;

// Nested loops, both cut. The outer cut forgets what the inner loop modifies (j, c).
// strata verify: all pass.
procedure Pairs(n : int, m : int, out c : int)
spec {
  requires int.ge(n, 0) && int.ge(m, 0);
  ensures [c_nonneg]: int.ge(c, 0);
}
{
  var i : int := 0;
  var j : int;
  c := 0;
  while (int.lt(i, n))
    invariant [outer]: int.le(0, i) && int.ge(c, 0)
  {
    j := 0;
    while (int.lt(j, m))
      invariant [inner]: int.le(0, j) && int.ge(c, 0)
    {
      c := int.add(c, 1);
      j := int.add(j, 1);
    }
    i := int.add(i, 1);
  }
};
