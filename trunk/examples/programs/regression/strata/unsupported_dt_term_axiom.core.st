//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `int` with the datatype term `f(v)` of its variable in an axiom
program Core;

// A `forall` over `int` in an axiom, about a datatype term of the bound variable that is not a
// constructor term (`f(v)`). Its facts only guard the axiom's body, so a model may make them
// false and the axiom says nothing about `f(3)`: the step-15 plugin reported a false UNSAFE
// (plans/strata-datatype-terms.md). The simplification cannot remove `f(v)`, so it is rejected.
// strata verify: [x3] passes.
datatype Point { MkPoint(x : int, y : int) };

function f(v : int) : Point;
axiom [def]: forall v : int :: f(v) == MkPoint(v, v);

procedure A() {
  assert [x3]: Point..x(f(3)) == 3;
};
