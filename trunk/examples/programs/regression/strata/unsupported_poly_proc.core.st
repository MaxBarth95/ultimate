//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: polymorphic procedure `Poly`
//#Result: unsupported: polymorphic function `id`
program Core;

// Twin of study s07: a polymorphic procedure keeps its type parameters, and so does `id`, since
// the program is not monomorphized; the plugin rejects both (Ultimate has no type parameters,
// study C1).
function id<T>(x : T) : T { x }
procedure Poly<T>(x : T, out y : T) spec { ensures [py]: y == x; } { y := id(x); };
procedure Caller() { var r : int; call Poly(5, out r); assert [r5]: r == 5; };
