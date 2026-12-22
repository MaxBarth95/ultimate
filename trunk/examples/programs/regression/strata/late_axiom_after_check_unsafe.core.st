//#Unsafe
program Core;

// The well-formedness check of `wf`'s body comes before the axiom, so the axiom does not help it
// (AXIOM-SCOPE.md).
//#Result: check wf_body_calls_Int.SafeDiv_0 (precondition of Int.SafeDiv: divisor is not zero) can be violated
// strata verify: [wf_body_calls_Int.SafeDiv_0] fails, [uses_axiom] passes. Same verdict.
function d(x : int) : int;
function wf(x : int) : int { int.safeDiv(x, d(x)) }
axiom [a]: forall x : int :: d(x) == 1;
procedure P() { assert [uses_axiom]: wf(4) == 4; };
