//#Safe
program Core;

// An axiom with a datatype quantifier that the witness rule rejects is dropped (the default,
// OVERAPPROX.md): fewer assumptions, so a proof stays sound. This claim does not need it.
// strata verify: [head] pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
axiom [all]: forall l : List :: p(l);
procedure P() {
  var l : List := Cons(1, Nil());
  assert [head]: List..head(l) == 1;
};
