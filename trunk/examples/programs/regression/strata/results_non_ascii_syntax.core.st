//#SyntaxError
program Core;

// A message of the exporter with a non-ASCII character reaches Ultimate's result unchanged.
//#Result: Unknown expr identifier ä
procedure P() { var x : int := 1; assert [a]: x == |ä|; };
