//#Safe
program Core;

// An `exists` over `int` in an assertion whose body builds a datatype term from the bound
// variable. The exporter guards the body with the facts of `MkPoint(v, 0)`, which Ultimate cannot
// derive for a witness; the step-15 plugin accepted it and Ultimate reported a false UNSAFE. The
// plugin now evaluates the selector of the constructor term, the guard becomes `true`, and the
// claim is `exists v :: v == a` (plans/strata-datatype-terms.md).
// strata verify: [ex] passes. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure P(a : int) {
  assert [ex]: exists v : int :: Point..x(MkPoint(v, 0)) == a;
};
