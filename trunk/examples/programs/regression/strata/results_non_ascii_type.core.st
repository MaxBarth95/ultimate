//#SyntaxError
program Core;

// A type error whose message has a non-ASCII character reaches Ultimate's result unchanged.
//#Result: no procedure named Q≠ is declared
procedure P() { call |Q≠|(); };
