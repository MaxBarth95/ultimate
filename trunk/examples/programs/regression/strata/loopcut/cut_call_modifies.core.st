//#Unknown
//#Result: overapproximation of the loop cut at its invariants
program Core;

// The loop changes c only through a call (an inout argument). The cut must forget c: if it kept c == 0, it would
// prove the false assertion `after`. Executing the loop gives a real violation (UNSAFE, .testignore).
// strata verify: [after] unknown.
procedure Bump(inout c : int)
spec {
  ensures [bumped]: c == int.add(old c, 1);
}
{
  c := int.add(c, 1);
};

procedure P()
{
  var i : int := 0;
  var c : int := 0;
  while (int.lt(i, 3))
    invariant [i_nonneg]: int.ge(i, 0)
  {
    call Bump(inout c);
    i := int.add(i, 1);
  }
  assert [after]: c == 0;
};
