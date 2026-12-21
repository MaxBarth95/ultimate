//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: call from procedure `Before`, line 11 to procedure `After`, line 13, across this axiom
program Core;

// Strata allows a call to a procedure declared later and uses its contract under the caller's
// axioms. Ultimate runs After's body, which assumes the axiom after Before, so the call is
// rejected (AXIOM-SCOPE.md).
// strata verify: [before_axiom] fails, [after_axiom] passes.
function f(x : int) : int;
procedure Before() { call After(); assert [before_axiom]: f(0) == 1; };
axiom [ax]: f(0) == 1;
procedure After() { assert [after_axiom]: f(0) == 1; };
