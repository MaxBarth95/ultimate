//#Safe
program Core;

// A `forall` over `int` in an assumption whose body builds a datatype term from the bound
// variable. Strata's assumption is false (take `v := a`), so the assertion is unreachable. With
// the exporter's guard, a model could make the facts of `MkPoint(v, 0)` false for every `v`, so the
// step-15 plugin reported a false UNSAFE. The plugin now evaluates the selector, and the assumption
// is `forall v :: v != a` (plans/strata-datatype-terms.md).
// strata verify: [unreach] passes. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure Q(a : int) {
  assume forall v : int :: !(Point..x(MkPoint(v, 0)) == a);
  assert [unreach]: false;
};
