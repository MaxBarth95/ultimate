procedure Double(n: int) returns (result: int);
  ensures result == (n * 2);

procedure Bigger(n: int) returns (result: int);
  ensures result > n;

procedure Strong(x: int) returns (y: int)
  ensures y == (x * 4);
{
  call y := Double(x);
  call y := Double(y);
}

procedure Weak(x: int) returns (y: int)
  ensures y == (x + 1);
{
  call y := Bigger(x);
}
