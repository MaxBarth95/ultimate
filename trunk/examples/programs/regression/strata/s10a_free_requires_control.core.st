//#Unsafe
program Core;

// Twin of study s10a, CallerControl: the free requires holds, so the assert is reached.
// strata verify: [reachable_false] fail. Same verdict.
procedure Callee(x : int) spec { free requires [fr]: int.gt(x, 0); } { };
procedure CallerControl() { call Callee(5); assert [reachable_false]: false; };
