//#Unsafe
program Core;

// Only what the program reaches is checked for support (pruning.md, part 1). The string
// function, the datatype with a type parameter, the polymorphic procedure without a check and the
// axiom about the string function are not reached from `Main`, the only procedure with a check,
// so the plugin drops them instead of rejecting the program. strata verify: [pos] fail.
datatype Wrap (a : Type) { MkWrap(val : a) };
function name(x : int) : string;
function wrap(x : int) : Wrap int { MkWrap(x) }
axiom [named]: forall x : int :: int.ge(str.len(name(x)), 0);
procedure Id<T>(x : T, out y : T) { y := x; };

procedure Main(n : int)
spec { requires [n_pos]: int.gt(n, 0); }
{
  assert [pos]: int.ge(n, 2);
};
