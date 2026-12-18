//#SyntaxError
program Core;

// Ill-typed: exit code 1, as `strata verify --type-check` rejects it.
procedure P(x : int, out y : int)
{
  y := true;
};
