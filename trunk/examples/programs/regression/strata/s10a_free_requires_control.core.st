//#Unsafe
program Core;

// Twin of study s10a, CallerControl: the free requires holds, so the assert is reached.
// strata verify: [reachable_false] fail. Same verdict.
// The exporter's `assume 5 > 0;` for the callee's free requires has no Strata counterpart: the trace
// shows only `free requires x > 0;` inside the call.
//#NotInResult: assume 5 > 0
procedure Callee(x : int) spec { free requires [fr]: int.gt(x, 0); } { };
procedure CallerControl() { call Callee(5); assert [reachable_false]: false; };
