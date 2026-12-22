//#Unknown
program Core;

// A `forall` over a datatype in an axiom: an assumption that the datatype facts may not refute
// where Strata would. It is over-approximated (OVERAPPROX.md): by default the axiom is dropped,
// so the claim, which needs it, gets a counterexample, and every counterexample is reported as
// unknown (program-wide flag). With `Datatype quantifiers in axioms = KEEP` this is SAFE. Was
// part of regression dt_claims (step 6); until step 15 this program was rejected.
//#Result: overapproximation of an axiom with a datatype quantifier (dropped)
// strata verify: [inst] passes.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
axiom [all]: forall l : List :: p(l);
procedure P() {
  assert [inst]: p(Cons(1, Nil()));
};
