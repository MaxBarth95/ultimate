//#Unsafe
program Core;

// Twin of study s06a, opaque callee: callers know it only through its contract.
// strata verify: [ob] pass, [opaque_callee] fail. Same verdict.
procedure OpaqueBody(out y : int) spec { ensures [ob]: int.ge(y, 0); } opaque { y := 5; };
procedure C2() { var r : int; call OpaqueBody(out r); assert [opaque_callee]: r == 5; };
