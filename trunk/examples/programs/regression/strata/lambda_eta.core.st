//#Safe
program Core;

// A function used as a value is its eta-expansion, a lambda (step 13). `applyTwice` has a
// function-typed parameter, so the plugin inlines it; both applications then have a lambda term
// in function position and are beta-reduced (LAMBDAS.md §3).
// strata verify: [b], [c] pass. Same verdict.
function add1(x : int) : int { int.add(x, 1) }
function applyTwice(f : int -> int, x : int) : int { f(f(x)) }

procedure P(y : int) {
  assert [b]: applyTwice(add1, 3) == 5;
  assert [c]: applyTwice(fun z : int => int.mul(z, y), 1) == int.mul(y, y);
};
