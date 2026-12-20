//#Unsafe
// The FunctionInliner must substitute the arguments of an inlined call
// simultaneously: ge(r, x) is r >= x, not r >= r. The postcondition is
// violated since r = x - 1 < x.
// Date: 2026-12-20

function ge(x: int, y: int): bool { x >= y }

procedure p(x: int) returns (r: int)
  ensures ge(r, x);
{
  r := x - 1;
}
