//#Safe
program Core;

// Twin of study s01a: `exit outer` leaves the labelled block, also from inside a loop. The
// exporter writes `goto outer$exit1`, never `break`.
// strata verify: 3 of 3 pass. Same verdict.
procedure P() {
  var i : int := 0;
  outer: {
    while (int.lt(i, 10))
      invariant int.le(i, 10)
    {
      if (i == 3) { exit outer; }
      i := int.add(i, 1);
    }
    assert [after_loop_not_via_exit]: i == 10;
  }
  assert [after_block]: int.le(i, 10);
};
