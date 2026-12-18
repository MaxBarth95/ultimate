procedure Half(x: int) returns (y: int);
  requires (x % 2) == 0;
  ensures (y + y) == x;

procedure Half$body(x: int) returns (y: int)
  requires (x % 2) == 0;
  ensures (y + y) == x;
{
  y := x / 2;
}

procedure Pos(x: int) returns (y: int);
  ensures y > 0;

procedure Pos$body(x: int) returns (y: int)
  ensures y > 0;
{
entry:
  goto entry$t1, entry$f1;
entry$t1:
  assume x > 0;
  goto pos;
entry$f1:
  assume !(x > 0);
  goto neg;
pos:
  y := x;
  return;
neg:
  y := 1;
  return;
}

procedure Caller(n: int) returns (r: int)
{
  call r := Half(n * 2);
  assert {:label "r_n"} r == n;
}
