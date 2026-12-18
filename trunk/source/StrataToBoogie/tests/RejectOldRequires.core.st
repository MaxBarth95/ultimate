program Core;

// `old` in a requires clause (study s35e): exit code 1.
procedure P(inout x : int) spec { requires [r]: old x == x; } { };
