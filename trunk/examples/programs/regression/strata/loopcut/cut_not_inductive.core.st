//#Unknown
//#Result: Unable to prove that loop invariant x_zero always holds after an iteration of the loop
program Core;

// The invariant holds on entry but not after an iteration: a real violation at the second visit of the loop
// head (UNSAFE when the loop is executed, .testignore). With the loop cut, the failing check comes after the cut,
// so it is reported as unknown.
// strata verify: [x_zero] unknown (maintenance).
procedure P()
{
  var i : int := 0;
  var x : int := 0;
  while (int.lt(i, 3))
    invariant [x_zero]: x == 0
  {
    x := int.add(x, 1);
    i := int.add(i, 1);
  }
};
