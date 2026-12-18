//#Safe
program Core;

// Quantifiers over datatypes where the exporter accepts them: an `exists` in an assumption (it
// only adds a witness), a `forall` in an assertion (the facts about the bound variable guard its
// body), a `forall` in an assumption, and an `exists` over `int` in an assertion (no
// datatype facts are involved).
// strata verify: all 3 goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

function p(l : List) : bool;

procedure P(x : int) {
  assume [some_pos]: exists k : List :: List..isCons(k) && int.gt(List..head!(k), x);
  assume [p_all]: forall k : List :: List..isCons(k) ==> p(k);
  assert [all]: forall k : List :: List..isCons(k) ==> List..isCons(k) && p(k);
  assert [int_ex]: exists y : int :: int.gt(y, x);
  assert [p_one]: p(Cons(x, Nil()));
};
