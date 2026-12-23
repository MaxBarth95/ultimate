//#Safe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously: lt(y, x) is y < x, not y < y.
// Date: 2026-12-20

function lt(x: int, y: int): bool { x < y }

procedure main()
{
  var x: int;
  var y: int;
  x := 5;
  y := 3;
  assert lt(y, x);
}
