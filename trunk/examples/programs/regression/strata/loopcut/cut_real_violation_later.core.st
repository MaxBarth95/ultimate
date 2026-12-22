//#Unsafe
//#Result: assertion real can be violated
program Core;

// A counterexample through the loop cut, and a real violation on a longer path (three calls) that does not pass
// the loop. The shortest counterexample goes through the cut; it is no violation (the cut overapproximates the
// loop), so the analysis goes on and finds the real violation, also when it stops after the first violation (as the
// settings of this folder do). Before, it stopped at the counterexample through the cut and said UNKNOWN.
// strata verify: [real] fails, [after] unknown.
procedure Step(x : int, out y : int)
spec { ensures [y_is_x]: y == x; }
{
  y := x;
};

procedure P(n : int, c : bool)
{
  var i : int := 0;
  if (c) {
    var k : int := n;
    call Step(k, out k);
    call Step(k, out k);
    call Step(k, out k);
    assert [real]: int.ge(k, 0);
  } else {
    while (int.lt(i, 10))
      invariant [i_nonneg]: int.ge(i, 0)
    {
      i := int.add(i, 1);
    }
    assert [after]: i == 10;
  }
};
