//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `List` in a formula that is proved
program Core;

// An `exists` over a datatype in an assertion is rejected: the datatype facts cover only
// the terms the program mentions, and the witness `Cons(x, Nil)` is not one of them, so Automizer
// would report a false counterexample. (Was regression test dt_exists_fresh; strata verify: unknown.)
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int) {
  assert [fresh]: exists k : List :: List..isCons(k) && List..head!(k) == x;
};
