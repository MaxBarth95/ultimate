procedure Callee(x: int)
  free requires x > 0;
  requires x > (-1);
{
}

procedure NoBody(x: int, y$in: int) returns (y: int);
  free requires (x + y$in) > 0;
  requires (x + y$in) >= 0;
  ensures y > y$in;

procedure Caller(a: int)
{
  var v: int;
  v := 1;
  assume a > 0;
  call Callee(a);
  assert {:label "after_call"} a > 0;
  assume ((a * 2) + v) > 0;
  call v := NoBody(a * 2, v);
  assert {:label "v_up"} v > 1;
}
