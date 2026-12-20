// Expected: correct (lt(3, 5)). Ultimate: incorrect, it expands lt(y, x) as y < y (FunctionInliner).
function lt(x: int, y: int): bool { x < y }

procedure main()
{
  var x: int;
  var y: int;
  x := 5;
  y := 3;
  assert lt(y, x);
}
