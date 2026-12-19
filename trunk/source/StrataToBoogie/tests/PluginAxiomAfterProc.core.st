program Core;

// Strata applies an axiom only to later declarations (study s30a): exit code 4 at the axiom.
function f(x : int) : int;
procedure Before() { assert [before_axiom]: f(0) == 1; };
axiom [ax]: f(0) == 1;
procedure After() { assert [after_axiom]: f(0) == 1; };
