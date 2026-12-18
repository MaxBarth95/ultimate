program Core;

// Lambdas are rejected (exit 4).
function twice(f : int -> int, x : int) : int { f(f(x)) }
procedure P(x : int) {
  assert [l]: twice(fun y : int => int.add(y, 1), x) == int.add(x, 2);
};
