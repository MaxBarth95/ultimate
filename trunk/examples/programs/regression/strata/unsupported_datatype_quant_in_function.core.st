//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` under a negation in a formula that is proved
program Core;

// Ultimate expands a function's body where it is used, in a formula of either polarity. The
// plugin inlines a function whose body has a quantifier over a datatype (pruning.md, part 3), so
// that each use is judged: here `!allPos(0)` proves an `exists` over `List`, and is rejected.
datatype List { Nil(), Cons(head : int, tail : List) };

function allPos(x : int) : bool { forall k : List :: List..isCons(k) ==> int.gt(List..head!(k), x) }

procedure P() { assert [t]: allPos(0) || !allPos(0); };
