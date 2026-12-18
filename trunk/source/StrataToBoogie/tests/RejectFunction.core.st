program Core;

// Functions belong to step 4: exit code 4 at the function's range.
function f(x : int) : int;

procedure P(x : int, out y : int)
spec {
  ensures (y == f(x));
}
{
  y := f(x);
};
