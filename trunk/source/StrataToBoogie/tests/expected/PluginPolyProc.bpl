function id<T>(x: T): T { x }

procedure Poly<T>(x: T) returns (y: T)
  ensures y == x;
{
  y := id(x);
}

procedure Caller()
{
  var r: int;
  havoc r;
  call r := Poly(5);
  assert {:label "r5"} r == 5;
}
