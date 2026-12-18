program Core;

// Labelled blocks: sibling blocks with the same label (study s32a), exit out of a loop (s01a),
// and exit from a nested block to an outer one. Every Boogie label is unique; no `break`.

procedure Siblings(c : bool)
{
  var y : int := 0;
  L: { if (c) { exit L; } y := 1; }
  L: { if (c) { exit L; } y := int.add(y, 1); }
  assert [y_value]: c ==> y == 0;
  assert [y_value2]: !c ==> y == 2;
};

procedure ExitLoop()
{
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

procedure Nested(c : bool, d : bool, out r : int)
{
  r := 0;
  A: {
    B: {
      while (true) {
        if (c) { exit A; }
        if (d) { exit B; }
        r := 1;
        exit B;
      }
    }
    r := int.add(r, 10);
    // An unused label produces no Boogie label.
    U: { r := int.add(r, 100); }
  }
};
