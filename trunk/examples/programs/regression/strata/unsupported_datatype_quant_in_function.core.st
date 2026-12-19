//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` in a function body, which Ultimate expands in formulas of either polarity
program Core;

// Ultimate expands a function's body where it is used, in a formula of either polarity, so a
// quantifier over a datatype in a body is rejected, even a `forall`.
datatype List { Nil(), Cons(head : int, tail : List) };

function allPos(x : int) : bool { forall k : List :: List..isCons(k) ==> int.gt(List..head!(k), x) }

procedure P() { assert [t]: allPos(0) || !allPos(0); };
