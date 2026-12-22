//#Unsafe
//#Result: assertion before_loop can be violated
program Core;

// A real violation before the loop, and a counterexample through the cut after it. The real violation is found
// (UNSAFE) whichever Automizer finds first: a counterexample through the cut is no violation, so the analysis goes
// on after it (cut_real_violation_later), and it stops at the real one. The check after the loop is then not
// analysed (with "Stop after first violation was found" off, it is reported as unknown).
// strata verify: [before_loop] fails, [after] unknown.
procedure P(n : int)
{
  var i : int := 0;
  assert [before_loop]: int.ge(n, 0);
  while (int.lt(i, 10))
    invariant [i_nonneg]: int.ge(i, 0)
  {
    i := int.add(i, 1);
  }
  assert [after]: i == 10;
};
