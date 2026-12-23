//#Safe
program Core;

// A `rec` function with a function-typed parameter that its termination lemma does not use, as
// Strata-Python's `List_map`: the lemma quantifies over `f` without applying it, and the plugin
// removes that variable (docs/strata-frontend/rec-function-params.md). The function itself is not
// reached, so pruning drops it; the lemma is a check and is kept.
// strata verify: [map_terminates_0], [ok] pass. Same verdict.
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function map (@[cases] l : IntList, f : int -> int) : IntList
{ if IntList..isNil(l) then Nil() else Cons(f(IntList..hd!(l)), map(IntList..tl!(l), f)) };
procedure P(x : int) { assert [ok]: int.add(x, 0) == x; };
