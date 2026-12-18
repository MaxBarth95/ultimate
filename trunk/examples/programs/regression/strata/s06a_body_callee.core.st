//#Safe
program Core;

// Twin of study s06a, callee with a body: the contract is weaker than the body.
// strata verify: [body_callee] unknown, since it replaces the call by the contract.
// Differs: under execution semantics the call enters the body, which sets y to 5.
procedure WithBody(out y : int) spec { ensures [wb]: int.ge(y, 0); } { y := 5; };
procedure C1() { var r : int; call WithBody(out r); assert [body_callee]: r == 5; };
