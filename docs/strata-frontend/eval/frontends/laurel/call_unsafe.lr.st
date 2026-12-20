// The callee's contract is too weak for the caller's assertion.
procedure twice(x: int) returns (r: int)
  requires x >= 0
  opaque
  ensures r >= x
{
    r := x + x
};

procedure main()
  opaque
{
    var a: int := twice(3);
    assert a == 6
};
