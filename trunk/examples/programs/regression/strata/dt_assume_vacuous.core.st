//#Unsafe
program Core;

// Known incompleteness: an assumption that no real list satisfies, false only because of a list
// the program does not mention (`Cons(x, Nil)`). The exporter accepts a `forall` in an
// assumption, and the facts cover only mentioned terms, so the solver finds no contradiction.
//#Result: assertion unreach can be violated
// strata verify: [unreach] unknown (z3 does not find the witness either).
// The assertion is unreachable, so Automizer's counterexample is false.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int) {
  assume [no_x]: forall k : List :: List..isCons(k) ==> List..head!(k) != x;
  assert [unreach]: false;
};
