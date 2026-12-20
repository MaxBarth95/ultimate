//#Unsupported
program Core;

// Quantifiers over a type that contains a function type are rejected (LAMBDAS.md §5.3): a model
// may contain only some of the functions. Directly, inside a map, and through a datatype field.
//#Result: unsupported: `forall` over `(int -> int)`, a type that contains a function type
//#Result: unsupported: `forall` over `(Map int (int -> int))`, a type that contains a function type
//#Result: unsupported: `forall` over `Box`, a type that contains a function type
// strata verify: [a], [b], [c] pass.
datatype Box { MkBox(fn : int -> int) };
procedure P() {
  assert [a]: forall f : int -> int :: f(0) == f(0);
  assert [b]: forall m : Map int (int -> int) :: m[0] == m[0];
  assert [c]: forall b : Box :: Box..fn(b) == Box..fn(b);
};
