//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `int` with the datatype term `m[i]` of its variable in an assumption
program Core;

// A `forall` over `int` in an assumption about a map value of a datatype at the bound variable.
// No list is both `Nil` and `Cons`, so the assertion is unreachable; with the guard, a model can
// make the facts of `m[i]` false and the assumption vacuous: the step-15 plugin reported a false
// UNSAFE (plans/strata-datatype-terms.md).
// strata verify: [unreach] unknown.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure M(m : Map int List) {
  assume forall i : int :: List..isNil(m[i]) && List..isCons(m[i]);
  assert [unreach]: false;
};
