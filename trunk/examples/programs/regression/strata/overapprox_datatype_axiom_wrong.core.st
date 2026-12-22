//#Unknown
program Core;

// Wrong twin of overapprox_datatype_axiom_safe: the claim fails, but an axiom was dropped, which is
// on no trace, so every counterexample is reported as unknown (program-wide flag). The claim mentions
// `p`, so the axiom is reached and not pruned (pruning.md).
//#Result: overapproximation of an axiom with a datatype quantifier (dropped)
// strata verify: [wrong] unknown (z3 builds no model with the quantified axiom). Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
axiom [all]: forall l : List :: p(l);
procedure P(x : int, l : List) {
  assert [wrong]: x == 1 || !p(l);
};
