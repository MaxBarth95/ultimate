program Core;

// An opaque procedure: callers use the contract-only `Half`, and `Half$body` checks the body.
procedure Half(x : int, out y : int)
spec {
  requires [x_even]: int.mod(x, 2) == 0;
  ensures [y_twice]: int.add(y, y) == x;
}
opaque
{
  y := int.div(x, 2);
};

// The same for a CFG body.
procedure Pos(x : int, out y : int)
spec {
  ensures [y_pos]: int.gt(y, 0);
}
opaque
cfg entry {
  entry: {
    branch (int.gt(x, 0)) goto pos else goto neg;
  }
  pos: { y := x; return; }
  neg: { y := 1; return; }
};

procedure Caller(n : int, out r : int)
{
  call Half(int.mul(n, 2), out r);
  assert [r_n]: r == n;
};
