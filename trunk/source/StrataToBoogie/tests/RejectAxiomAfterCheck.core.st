program Core;

// An axiom after a check that Strata generates (here a well-formedness lemma of wf) is rejected:
// the check, a lemma, is in Strata's scope rule too (exit 4).
function wf(x : int, y : int) : int requires y != 0; { int.safeDiv(x, y) }
axiom [a]: wf(4, 2) == 2;
procedure P() { };
