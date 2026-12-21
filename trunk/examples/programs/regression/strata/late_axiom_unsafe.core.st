//#Unsafe
program Core;

// Study s30a: Strata applies an axiom only to later declarations. Before is checked without the
// axiom, After with it (AXIOM-SCOPE.md).
//#Result: assertion before_axiom can be violated
// strata verify: [before_axiom] fails, [after_axiom] passes. Same verdict.
function f(x : int) : int;
procedure Before() { assert [before_axiom]: f(0) == 1; };
axiom [ax]: f(0) == 1;
procedure After() { assert [after_axiom]: f(0) == 1; };
