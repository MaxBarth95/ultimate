//#Unsafe
//#Result: assertion before_loop can be violated
//#Result: overapproximation of the loop cut at its invariants
program Core;

// A real violation before the loop, and a counterexample through the cut after it. The settings of the loop cut
// do not stop at the first counterexample, so the real violation is found (UNSAFE) whichever Automizer finds first;
// the one through the cut is reported as unknown.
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
