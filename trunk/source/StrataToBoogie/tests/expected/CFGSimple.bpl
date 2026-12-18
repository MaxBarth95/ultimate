procedure Max(x: int, y: int) returns (m: int)
  ensures m >= x;
  ensures m >= y;
  ensures (m == x) || (m == y);
{
entry:
  goto entry$t1, entry$f1;
entry$t1:
  assume x >= y;
  goto then_branch;
entry$f1:
  assume !(x >= y);
  goto else_branch;
then_branch:
  m := x;
  goto done;
else_branch:
  m := y;
  goto done;
done:
  return;
}

procedure CountUp(n: int) returns (y: int)
  requires n >= 0;
  ensures y == n;
{
entry:
  y := 0;
  goto loop;
loop:
  assert {:label "loopInvariant"} y <= n;
  goto loop$t1, loop$f1;
loop$t1:
  assume y < n;
  goto body;
loop$f1:
  assume !(y < n);
  goto done;
body:
  y := y + 1;
  goto loop;
done:
  return;
}
