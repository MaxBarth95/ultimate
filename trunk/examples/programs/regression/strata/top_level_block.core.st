//#Unsafe
//#Result: assertion wrong can be violated
program Core;

// A top-level block command is a procedure without a name (Strata's `translateBlockCommand`).
// It becomes `$block1`, marked `{:strata_block}`, verified like any procedure. A program has at
// most one (Strata names it "" and rejects a second).
{
  var c : int := 2;
  var y : int := 5;
  assert [sum]: int.add(c, y) == 7;
  assert [wrong]: c == 3;
};

procedure P(x : int, out r : int)
spec { ensures [pos]: r == int.add(x, 1); }
{ r := int.add(x, 1); };

