//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` in an assumption (`assume`)
program Core;

// Was regression dt_assume_vacuous (step 6): an assumption that no real list satisfies, false
// only because of a list the program does not mention (`Cons(x, Nil)`). The facts cover only
// mentioned terms, so Automizer found no contradiction and reported a counterexample at the
// unreachable assertion. A `forall` over a datatype in an assumption is now rejected.
// strata verify: [unreach] unknown.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int) {
  assume [no_x]: forall k : List :: List..isCons(k) ==> List..head!(k) != x;
  assert [unreach]: false;
};
