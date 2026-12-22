//#Unsafe
program Core;

// Wrong twin of fnparam_lemma_applied: when `f` holds for the head, the recursive call is on a
// list that need not be smaller. The termination lemma, with `f(hd(l))` replaced by a boolean
// variable, fails, and the counterexample is real: for l = Cons(1, Nil()) and f the constant
// true, `bad` calls itself with the same arguments forever.
//#Result: lemma bad_terminates_0 can be violated
// strata verify: [bad_terminates_0] unknown, [ok] passes. Differs: Strata does not confirm the
// counterexample.
datatype IntList { Nil(), Cons(hd : int, tl : IntList) };
rec function bad (@[cases] l : IntList, f : int -> bool) : int
{ if IntList..isCons(l) then (if f(IntList..hd!(l)) then bad(Cons(1, Nil()), f) else 0) else 0 };
procedure P(x : int) { assert [ok]: int.add(x, 0) == x; };
