//#Safe
program Core;

// A `rec` function whose function-typed parameter decides the recursion, as Strata-Python's
// `List_filter`: its two termination lemmas have `f(hd(l))` as a hypothesis. The plugin replaces
// `f` by one boolean variable for its one argument (docs/strata-frontend/rec-function-params.md).
// strata verify: [filter_terminates_0], [filter_terminates_1], [ok] pass. Same verdict.
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function filter (@[cases] l : IntList, f : int -> bool) : IntList
{ if IntList..isNil(l) then Nil()
  else if f(IntList..hd!(l)) then Cons(IntList..hd!(l), filter(IntList..tl!(l), f))
  else filter(IntList..tl!(l), f) };
procedure P(x : int) { assert [ok]: int.add(x, 0) == x; };
