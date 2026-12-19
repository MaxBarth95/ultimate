//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `List` in a formula that is proved
program Core;

// The rule does not look for a witness among the terms: an `exists` over a datatype in an
// assertion is rejected even when the program mentions one, `Cons(x, l)` here.
// (Was regression test dt_exists, which Automizer proved; strata verify: [nil] unknown,
// [given] passes.)
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int, l : List) {
  assert [given]: exists k : List :: k == Cons(x, l) && List..head!(k) == x;
};
