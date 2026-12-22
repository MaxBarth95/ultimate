//#Unsupported
program Core;

// A `rec` function with a function-typed parameter that the program applies stays rejected, for
// the quantifier over `f` in its definition: `f` is passed on to the recursive call, so it cannot
// be eliminated (docs/strata-frontend/rec-function-params.md). The plugin drops every `rec`
// definition, so this rejection guards a quantifier Ultimate never gets; it is kept because the
// exporter writes no value for `count(Cons(...), fun x => ...)` (it does not treat a lambda as
// ground), while the plugin treats the application as ground and does not flag it: without the
// rejection, Ultimate reports [two] as violated (a false UNSAFE).
//#Result: unsupported: `forall` over `(int -> bool)`, a type that contains a function type
// strata verify: [count_terminates_0], [two] pass.
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function count (@[cases] l : IntList, f : int -> bool) : int
{ if IntList..isNil(l) then 0 else int.add(if f(IntList..hd!(l)) then 1 else 0, count(IntList..tl!(l), f)) };
procedure P() {
  assert [two]: count(Cons(1, Cons(0, Cons(3, Nil()))), fun x : int => int.gt(x, 0)) == 2;
};
