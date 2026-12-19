program Core;

// A `rec` function without parameters.
rec function c () : int
  decreases 0
{ int.add(c(), 1) };
procedure P() { assert [one]: 1 == 1; };
