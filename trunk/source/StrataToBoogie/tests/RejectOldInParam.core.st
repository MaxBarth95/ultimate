program Core;

// Strata types `old` only for inout parameters (study s35b): exit code 1.
procedure P(a : int) spec { ensures [e]: old a == a; } { };
