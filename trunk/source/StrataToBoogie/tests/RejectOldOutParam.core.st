program Core;

// `old` of an out parameter (study s35c): exit code 1.
procedure P(out y : int) spec { ensures [e]: old y == y; } { y := 1; };
