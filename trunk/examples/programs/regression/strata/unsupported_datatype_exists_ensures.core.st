//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `List` in an `ensures`, which the body proves
program Core;

// An `exists` over a recursive datatype in a checked `ensures` is proved in the body: rejected.
// (`exists` over a non-recursive datatype is expanded instead, pruning.md.)
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int)
spec {
  ensures [exists_some]: exists o : List :: List..isCons(o) && List..head!(o) == x;
}
{
};
