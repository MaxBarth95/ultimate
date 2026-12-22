//#Unsafe
program Core;

// An axiom over a type only: it makes `T` a singleton, but only for the declarations after it
// (AXIOM-SCOPE.md).
//#Result: assertion before_one can be violated
// strata verify: [before_one] fails, [after_one] passes. Same verdict.
type T;
procedure Before(a : T, b : T) { assert [before_one]: a == b; };
axiom [one]: forall x : T, y : T :: x == y;
procedure After(a : T, b : T) { assert [after_one]: a == b; };
