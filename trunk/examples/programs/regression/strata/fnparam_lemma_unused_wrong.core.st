//#Unsafe
program Core;

// Wrong twin of fnparam_lemma_unused: the lemma is checked and holds, the program's claim fails.
//#Result: assertion bad can be violated
//#NotInResult: map_terminates_0 can be violated
// strata verify: [map_terminates_0] passes, [bad] fails. Same verdict.
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function map (@[cases] l : IntList, f : int -> int) : IntList
{ if IntList..isNil(l) then Nil() else Cons(f(IntList..hd!(l)), map(IntList..tl!(l), f)) };
procedure P(x : int) { assert [bad]: int.add(x, 1) == x; };
