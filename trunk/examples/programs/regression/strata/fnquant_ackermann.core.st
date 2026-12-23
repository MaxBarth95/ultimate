//#Safe
program Core;

// Quantifiers over a function type whose variable is only applied: the plugin replaces the
// variable by one variable per distinct argument, with `t_i == t_j ==> b_i == b_j` between them
// (Ackermann's reduction, docs/strata-frontend/rec-function-params.md). Exact, since a function
// type denotes all functions. One argument; two arguments; an `exists`; an unused variable.
// strata verify: [one], [two], [unused] pass, [witness] unknown. Ultimate proves [witness]
// (the function with f(0) = 1, f(1) = 2).
procedure P(x : int, y : int) {
  assert [one]: forall f : int -> bool :: f(x) || !f(x);
  assert [two]: forall f : int -> int :: x == y ==> f(x) == f(y);
  assert [witness]: exists f : int -> int :: f(0) == 1 && f(1) == 2;
  assert [unused]: forall f : int -> int :: int.add(x, 0) == x;
};
