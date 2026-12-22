//#Safe
program Core;

// A `forall` over `int` in an assumption that equates a constructor term of the bound variables
// with a parameter. No `p` equals `MkPoint(v, w)` for all `v` and `w`, so the assertion is
// unreachable; the step-15 plugin reported a false UNSAFE. The plugin now writes the equality as
// `Point..isMkPoint(p) && Point..x(p) == v && Point..y(p) == w`, which needs only the facts of
// `p` (plans/strata-datatype-terms.md).
// strata verify: [unreach] passes. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure R(p : Point) {
  assume forall v : int, w : int :: MkPoint(v, w) == p;
  assert [unreach]: false;
};
