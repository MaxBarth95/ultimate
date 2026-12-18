//#Safe
program Core;

// Acyclicity: a list is never its own tail. The size facts (`List$size`, the height) give
// `size(Cons(1, l)) > size(l)`, so `l == Cons(1, l)` is contradictory.
// strata verify: [acyclic] passes. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(l : List) {
  assert [acyclic]: l != Cons(1, l);
};
