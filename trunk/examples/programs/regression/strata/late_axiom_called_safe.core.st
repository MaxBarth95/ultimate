//#Safe
program Core;

// A later procedure calls an earlier one. Ultimate runs Before's body with the axiom as well,
// which removes executions only; Before's own entry is checked without it (AXIOM-SCOPE.md).
// strata verify: [before_ok] passes, [after_axiom] unknown: Strata uses Before's contract, which is
// empty, and Ultimate its body (LIMITATIONS.md, section 2, Calls).
function f(x : int) : int;
procedure Before(out r : int) { r := 1; assert [before_ok]: r == 1; };
axiom [ax]: f(0) == 1;
procedure After() { var r : int; call Before(out r); assert [after_axiom]: f(0) == r; };
