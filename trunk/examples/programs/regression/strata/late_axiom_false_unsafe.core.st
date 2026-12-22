//#Unsafe
program Core;

// An inconsistent axiom after a procedure: it must not make the earlier procedure hold. Only the
// later one holds vacuously (AXIOM-SCOPE.md).
//#Result: assertion before_false can be violated
// strata verify: [before_false] fails, [after_false] passes. Same verdict.
procedure Before(x : int) { assert [before_false]: x == 0; };
axiom [bad]: false;
procedure After(x : int) { assert [after_false]: x == 0; };
