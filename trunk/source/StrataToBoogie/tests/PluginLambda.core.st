program Core;

// Lambdas (step 13) are lifted to marked functions with a defining axiom; the plugin rejects them.
function twice(f : int -> int, x : int) : int { f(f(x)) }
procedure P(x : int) {
  assert [l]: twice(fun y : int => int.add(y, 1), x) == int.add(x, 2);
};
