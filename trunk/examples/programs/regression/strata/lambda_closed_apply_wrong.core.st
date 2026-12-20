//#Unsafe
program Core;

// Wrong twin of lambda_closed_apply. After beta-reduction the query has no quantifier, so the
// counterexample is exact.
//#Result: assertion wrong can be violated
// strata verify: [wrong] unknown (its definition of the lambda stays quantified). Ultimate is
// stronger here.
function apply (f : int -> int, x : int) : int { f(x) }
procedure P() {
  var r : int := apply(fun x : int => int.add(x, 1), 5);
  assert [wrong]: r == 7;
};
