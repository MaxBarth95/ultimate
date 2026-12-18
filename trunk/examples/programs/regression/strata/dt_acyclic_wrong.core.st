//#Unsafe
program Core;

// Control for the size facts: they must not refute an equation that holds. A list is the
// list built from its own fields.
//#Result: assertion not_rebuilt can be violated
// strata verify: [not_rebuilt] fails; 2 pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(l : List) {
  assume [cons]: List..isCons(l);
  assert [not_rebuilt]: l != Cons(List..head(l), List..tail(l));
};
