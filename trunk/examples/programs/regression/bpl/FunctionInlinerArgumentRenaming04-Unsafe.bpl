//#Unsafe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously, also if the arguments are a rotation of the parameters:
// f(z, x, y) with x = 1, y = 2, z = 3 is 312, not 333.
// Date: 2026-12-20

function f(x: int, y: int, z: int): int { 100 * x + 10 * y + z }

procedure main()
{
  var x: int;
  var y: int;
  var z: int;
  x := 1;
  y := 2;
  z := 3;
  assert f(z, x, y) == 333;
}
