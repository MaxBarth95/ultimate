program Core;

// `rec` functions that the program never applies: only Strata's termination and
// well-formedness lemmas are checked. `len` recurses structurally, so its termination lemma
// speaks about `List..adtRank`, which becomes `List$size`; the rank axioms that `termCheck`
// adds as hypotheses are dropped. `down` has an int measure and a `requires`.
datatype List { Nil(), Cons(head : int, tail : List) };
rec function len (@[cases] xs : List) : int
{ if List..isNil(xs) then 0 else int.add(1, len(List..tail!(xs))) };
rec function down (n : int) : int
  requires int.ge(n, 0);
  decreases n
{ if n == 0 then 0 else down(int.sub(n, 1)) };
procedure P(x : int) {
  assert [unrelated]: int.add(x, 0) == x;
};
