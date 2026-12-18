procedure InLoop()
{
  var i: int;
  var x: int;
  i := 0;
  while (i < 3)
    invariant i >= 0;
  {
    havoc x;
    if (i > 0) {
      assert {:label "keeps_value"} x == 5;
    }
    x := 5;
    i := i + 1;
  }
}

procedure Fresh(c: bool)
{
  var x: int;
  var y: int;
  havoc x;
  assert {:label "fresh_is_zero"} x == 0;
  if (c) {
    havoc y;
    assert {:label "fresh_in_branch"} y == 0;
  }
}

procedure SiblingLocals(c: bool)
{
  var x: int;
  var x$v2: bool;
  var a: int;
  var b: bool;
  var x$v3: int;
  var x$v4: bool;
  if (c) {
    x := 1;
    assert {:label "int_x"} x == 1;
  } else {
    x$v2 := true;
    assert {:label "bool_x"} x$v2;
  }
  havoc a;
  havoc b;
  while (b)
  {
    while (a > 0)
    {
      havoc x$v3;
      a := a - 1;
    }
    havoc x$v4;
    b := x$v4;
  }
}
