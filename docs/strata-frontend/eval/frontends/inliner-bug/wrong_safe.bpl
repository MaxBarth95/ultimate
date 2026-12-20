// Expected: incorrect (r = x - 1 < x). Ultimate: correct, it expands ge(r, x) as r >= r (FunctionInliner).
function ge(x: int, y: int): bool { x >= y }

procedure p(x: int) returns (r: int)
  ensures ge(r, x);
{
  r := x - 1;
}
