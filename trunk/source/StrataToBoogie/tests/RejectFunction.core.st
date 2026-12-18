program Core;

// Functions with a body belong to step 4: exit code 4 at the function's range.
function f(x : int) : int { int.add(x, 1) }

procedure P(x : int, out y : int)
spec {
  ensures (y == f(x));
}
{
  y := f(x);
};
