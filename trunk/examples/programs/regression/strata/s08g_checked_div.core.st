//#Unsafe
program Core;

// Twin of study s08g, procedure Safe: int.safeDiv checks its divisor (study S4).
// strata verify: [init_calls_Int.SafeDiv_0] fail. Same verdict.
procedure Safe(x : int, y : int) { var r : int := int.safeDiv(x, y); };
