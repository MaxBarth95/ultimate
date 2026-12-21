//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `List` in a formula that is proved
program Core;

// An `exists` over a recursive datatype in a loop invariant is proved on entry and after each
// iteration: rejected. (`exists` over a non-recursive datatype is expanded instead, pruning.md.)
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(n : int) {
  var i : int := 0;
  while (int.lt(i, n))
    invariant exists o : List :: List..isCons(o) && List..head!(o) == i
  {
    i := int.add(i, 1);
  }
};
