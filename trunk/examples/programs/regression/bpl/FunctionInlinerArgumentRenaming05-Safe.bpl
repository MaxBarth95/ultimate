//#Safe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously, also for nested calls in the arguments and for calls in the
// body of an inlined function.
// With x = 10 and y = 3: sub(sub(y, x), x) = (3 - 10) - 10 = -17 and
// subSwapped(x, y) = sub(y, x) = 3 - 10 = -7.
// Date: 2026-12-20

function sub(x: int, y: int): int { x - y }

function subSwapped(x: int, y: int): int { sub(y, x) }

procedure main()
{
  var x: int;
  var y: int;
  x := 10;
  y := 3;
  assert sub(sub(y, x), x) == -17;
  assert subSwapped(x, y) == -7;
}
