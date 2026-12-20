//#Unsafe
program Core;

// Three failing checks on independent paths and one that holds. With AutomizerBpl.epf Automizer stops at the first
// violation and reports the other checks as not analyzed; AutomizerBpl-Strata.epf turns "Stop after first violation
// was found" off, so all three violations are reported.
// strata verify: [pos_x] fail, [small_y] fail, [r_pos] fail, [sum_ok] pass.
procedure Check(x : int, y : int, out r : int)
spec {
  ensures [r_pos]: int.gt(r, 0);
}
{
  if (int.gt(x, 10)) {
    assert [pos_x]: int.gt(x, 20);
  }
  if (int.lt(y, 0)) {
    assert [small_y]: int.gt(y, int.neg(5));
  }
  assert [sum_ok]: (int.add(x, 0) == x);
  r := x;
};
