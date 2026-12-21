//#Safe
program Core;

// A loop left by `exit` (a goto out of the loop in Boogie). Both ways out of the cut loop satisfy the assertion.
// strata verify: all pass.
procedure Find(n : int, out found : bool)
spec {
  requires int.ge(n, 0);
  ensures [found_after_3]: found ==> int.gt(n, 3);
}
{
  var i : int := 0;
  found := false;
  search: {
    while (int.lt(i, n))
      invariant [i_nonneg]: int.ge(i, 0)
      invariant [not_found]: found == false
    {
      if (i == 3) {
        found := true;
        exit search;
      }
      i := int.add(i, 1);
    }
  }
};
