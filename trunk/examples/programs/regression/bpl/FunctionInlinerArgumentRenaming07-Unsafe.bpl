//#Unsafe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously, also for calls in the body of an inlined function.
// With x = 10 and y = 3: subSwapped(x, y) = sub(y, x) = 3 - 10 = -7, not 0.
// Date: 2026-12-20

function sub(x: int, y: int): int { x - y }

function subSwapped(x: int, y: int): int { sub(y, x) }

procedure main()
{
  var x: int;
  var y: int;
  x := 10;
  y := 3;
  assert subSwapped(x, y) == 0;
}
