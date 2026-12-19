//#Safe
program Core;

// Quantifiers over datatypes where the exporter accepts them: an `exists` in an assumption (it
// only adds a witness), a `forall` in an assertion (the facts about the bound variable guard its
// body), and an `exists` over `int` in an assertion (no datatype facts are involved). (A
// `forall` in an assumption is rejected since step 8: RejectDatatypeForallRequires in the
// exporter's tests.)
// strata verify: both goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int) {
  assume [some_pos]: exists k : List :: List..isCons(k) && int.gt(List..head!(k), x);
  assert [all]: forall k : List :: List..isCons(k) ==> !List..isNil(k) && List..isCons(k);
  assert [int_ex]: exists y : int :: int.gt(y, x);
};
