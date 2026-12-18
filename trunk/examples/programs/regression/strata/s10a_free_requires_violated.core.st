//#Safe
program Core;

// Twin of study s10a, Caller: a violated free requires is not reported, and the caller assumes
// it, so the path ends there.
// strata verify: [unreachable_false] pass. Same verdict.
procedure Callee(x : int) spec { free requires [fr]: int.gt(x, 0); } { };
procedure Caller() { call Callee(int.neg(5)); assert [unreachable_false]: false; };
