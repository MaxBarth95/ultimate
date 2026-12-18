//#Safe
program Core;

// Twin of study s34a: free requires P before requires Q, where Q follows from P. The caller
// assumes P before the call, so Q is checked under P.
// strata verify: [$__callElimAssert_q_2] and [after_call] pass. Same verdict.
procedure Callee(x : int) spec { free requires [fr]: int.gt(x, 0); requires [q]: int.gt(x, int.neg(1)); } { };
procedure Caller(a : int) { call Callee(a); assert [after_call]: int.gt(a, 0); };
