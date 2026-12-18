//#Unsafe
program Core;

// Twin of study s06a, bodyless callee: only its contract is known.
// strata verify: [bodyless_callee] fail. Same verdict.
procedure NoBody(out y : int) spec { ensures [nb]: int.ge(y, 0); };
procedure C3() { var r : int; call NoBody(out r); assert [bodyless_callee]: r == 5; };
