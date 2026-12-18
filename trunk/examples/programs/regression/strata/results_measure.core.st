//#Unsafe
program Core;

// A loop measure that does not decrease: the check that the exporter writes for `decreases` is
// named after what it checks, and the measure at the start of the iteration is `decreases`.
//#Result: check measure_decrease (the decreases measure of the loop decreases) can be violated
//#Result: assert 3 - i < decreases;
//#NotInResult: $dec
// strata verify: [i_nonneg] passes, the measure check is unknown.
procedure Spin(n : int)
{
  var i : int := 0;
  while (int.lt(i, 3)) decreases int.sub(3, i) invariant [i_nonneg]: int.ge(i, 0) {
    i := int.add(i, 0);
  }
};
