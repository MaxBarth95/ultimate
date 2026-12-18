procedure Siblings(c: bool)
{
  var y: int;
  y := 0;
  if (c) {
    goto L$exit1;
  }
  y := 1;
L$exit1:
  if (c) {
    goto L$exit2;
  }
  y := y + 1;
L$exit2:
  assert {:label "y_value"} c ==> (y == 0);
  assert {:label "y_value2"} (!c) ==> (y == 2);
}

procedure ExitLoop()
{
  var i: int;
  i := 0;
  while (i < 10)
    invariant i <= 10;
  {
    if (i == 3) {
      goto outer$exit1;
    }
    i := i + 1;
  }
  assert {:label "after_loop_not_via_exit"} i == 10;
outer$exit1:
  assert {:label "after_block"} i <= 10;
}

procedure Nested(c: bool, d: bool) returns (r: int)
{
  r := 0;
  while (true)
  {
    if (c) {
      goto A$exit1;
    }
    if (d) {
      goto B$exit2;
    }
    r := 1;
    goto B$exit2;
  }
B$exit2:
  r := r + 10;
  r := r + 100;
A$exit1:
}
