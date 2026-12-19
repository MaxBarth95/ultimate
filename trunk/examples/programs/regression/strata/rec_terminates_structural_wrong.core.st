//#Unsafe
program Core;

// A structural `rec` function whose recursive call is not on a smaller list: for
// `xs = Cons(2, Nil())`, `Cons(1, Nil())` has the same height, which satisfies Strata's rank
// axioms. The termination lemma, with `List..adtRank` as `List$size` and the rank axioms
// dropped, fails.
//#Result: lemma f_terminates_0 can be violated
// strata verify: [f_terminates_0] unknown, [ok] passes. Differs: Strata cannot confirm the
// counterexample (xs = Cons(2, Nil()), whose rank need not exceed that of Cons(1, Nil())).
datatype List { Nil(), Cons(head : int, tail : List) };
rec function f (@[cases] xs : List) : int
{ if List..isCons(xs) then f(Cons(1, Nil())) else 0 };
procedure P(x : int) { assert [ok]: x == x; };
