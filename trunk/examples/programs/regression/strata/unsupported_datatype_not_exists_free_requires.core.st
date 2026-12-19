//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `List` under a negation in a `free requires`, which is assumed
program Core;

// A negated `exists` over a datatype in a free `requires` has universal force in an
// assumption: rejected.
datatype List { Nil(), Cons(head : int, tail : List) };
procedure P(x : int)
spec { free requires [none_x]: !(exists k : List :: List..isCons(k) && List..head!(k) == x); }
{
  assert [unreach]: false;
};
