const c: int;
axiom c == 1;
function h(c$v2: int): int;

procedure P(c$v2: int) returns (r: int)
{
  var c2: int;
  c2 := c$v2;
  r := c2;
}

procedure Q() returns (r: int)
{
  var c$v2: bool;
  c$v2 := true;
  r := 1;
}
