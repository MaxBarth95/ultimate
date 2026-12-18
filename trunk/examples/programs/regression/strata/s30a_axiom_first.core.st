//#Safe
program Core;

// Twin of study s30a with the axiom before both procedures, the form the exporter accepts. With
// the axiom between them (the original s30a) the exporter rejects the program, because Strata
// applies an axiom only to later declarations and Boogie to all.
// strata verify: [before_axiom] and [after_axiom] pass. Same verdict.
function f(x : int) : int;
axiom [ax]: f(0) == 1;
procedure Before() { assert [before_axiom]: f(0) == 1; };
procedure After() { assert [after_axiom]: f(0) == 1; };
