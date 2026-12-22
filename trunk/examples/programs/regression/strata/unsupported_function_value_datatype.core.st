//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: function type `(int -> Point)`, whose result type has a datatype
program Core;

// The exporter writes no datatype facts for the result of applying a function-typed value, so
// Ultimate does not know that `f(3)` is built by `MkPoint`: the step-15 plugin reported a false
// UNSAFE (plans/strata-datatype-terms.md).
// strata verify: [ok] passes.
datatype Point { MkPoint(x : int, y : int) };

procedure AR(f : int -> Point) {
  assert [ok]: Point..isMkPoint(f(3));
};
