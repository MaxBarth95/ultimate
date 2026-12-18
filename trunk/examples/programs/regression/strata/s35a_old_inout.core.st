//#Safe
program Core;

// Twin of study s35a: old on an inout parameter is its entry value, in the contract, in the body
// and for the caller. (old on anything else is a type error, study s35b-s35e.)
// strata verify: 3 of 3 pass. Same verdict.
procedure Inc(inout x : int) spec { ensures [inc]: x == int.add(old x, 1); } { x := int.add(x, 1); };
procedure Body(inout x : int) { x := int.add(x, 1); assert [old_in_body]: x == int.add(old x, 1); };
procedure Caller() { var v : int := 3; call Inc(inout v); assert [caller]: v == 4; };
