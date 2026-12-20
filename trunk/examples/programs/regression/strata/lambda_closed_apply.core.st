//#Safe
program Core;

// Step 15 (docs/strata-frontend/LAMBDAS.md): a closed lambda passed to a function that applies it.
// The plugin inlines `apply` (its signature has a function type) and beta-reduces the application
// of the lambda term, so no definition is left.
// strata verify: [ok] pass. Same verdict.
function apply (f : int -> int, x : int) : int { f(x) }
procedure P() {
  var r : int := apply(fun x : int => int.add(x, 1), 5);
  assert [ok]: r == 6;
};
