//#Unknown
//#Result: overapproximation of an axiom with a datatype quantifier (dropped)
program Core;

// A `forall` over `int` in an axiom, about a datatype term of the bound variable that is not a
// constructor term (`f(v)`). Its facts only guard the axiom's body, so a model may make them
// false and the axiom says nothing about `f(3)`: the step-15 plugin reported a false UNSAFE
// (plans/strata-datatype-terms.md). The simplification cannot remove `f(v)`, so the witness rule
// refuses the axiom; with over-approximation on (the default, OVERAPPROX.md) the axiom is dropped and
// the counterexample is reported as unknown; with it off, the plugin rejects the axiom with
// "`forall` over `int` with the datatype term `f(v)` of its variable in an axiom".
// strata verify: [x3] passes.
datatype Point { MkPoint(x : int, y : int) };

function f(v : int) : Point;
axiom [def]: forall v : int :: f(v) == MkPoint(v, v);

procedure A() {
  assert [x3]: Point..x(f(3)) == 3;
};
