//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` under a negation in a formula that is proved
program Core;

// A `forall` over a datatype under a negation in an assertion is an `exists`: rejected.
// The `forall` in the hypothesis of the implication is fine.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P() {
  assert [ok]: forall k : List :: List..isNil(k) || List..isCons(k);
  assert [neg]: !(forall k : List :: List..isNil(k));
};
