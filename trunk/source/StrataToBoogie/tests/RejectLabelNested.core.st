program Core;

// A block label that repeats an enclosing one (study s32b): Strata's type error, exit code 1.
procedure P() { L: { L: { exit L; } } };
