//#SyntaxError
program Core;

// Syntax error: exit code 1 with the parser's range.
procedure P(x : int, out y : int)
{
  y := x +;
};
