//#Safe
program Core;

// Loop cut (loopcut/AutomizerBpl-CutLoops.epf): the nonlinear invariant s_sum proves the range check
// s_int32 and the postcondition, as in jverify's GaussianSum. Without the cut Automizer iterates the loop and does
// not find the invariant (timeout).
// strata verify: all pass.
procedure Gauss(n : int, out s : int)
spec {
  requires [n_range]: int.ge(n, 0) && int.le(n, 65535);
  ensures [sum]: int.mul(2, s) == int.mul(n, int.add(n, 1));
}
{
  var i : int := 0;
  s := 0;
  while (int.lt(i, n))
    invariant [i_range]: int.le(0, i) && int.le(i, n)
    invariant [s_sum]: int.mul(2, s) == int.mul(i, int.add(i, 1))
  {
    i := int.add(i, 1);
    s := int.add(s, i);
    assert [s_int32]: int.le(s, 2147483647);
  }
};
