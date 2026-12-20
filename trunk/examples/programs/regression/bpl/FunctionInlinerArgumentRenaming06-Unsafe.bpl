//#Unsafe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously, also for nested calls in the arguments.
// With x = 10 and y = 3: sub(sub(y, x), x) = (3 - 10) - 10 = -17, not 0.
// Date: 2026-12-20

function sub(x: int, y: int): int { x - y }

procedure main()
{
  var x: int;
  var y: int;
  x := 10;
  y := 3;
  assert sub(sub(y, x), x) == 0;
}
