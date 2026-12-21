//#Safe
program Core;

// An axiom after a check that Strata generates (here the well-formedness lemma of wf's body) and
// a procedure that uses it. The check is a lemma, so the scope rule applies to it too
// (AXIOM-SCOPE.md).
// strata verify: [wf_body_calls_Int.SafeDiv_0] and [uses_axiom] pass. Same verdict.
function wf(x : int, y : int) : int requires y != 0; { int.safeDiv(x, y) }
function h(x : int) : int;
axiom [a]: h(4) == 2;
procedure P() { assert [uses_axiom]: h(4) == 2; };
