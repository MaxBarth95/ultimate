program Core;

// Twin of study s07: a polymorphic procedure is rejected (exit 4); Ultimate has no type
// parameters (study C1), and Strata's monomorphization covers functions only.
function id<T>(x : T) : T { x }
procedure Poly<T>(x : T, out y : T) spec { ensures [py]: y == x; } { y := id(x); };
procedure Caller() { var r : int; call Poly(5, out r); assert [r5]: r == 5; };
