program Core;

// The rule does not look for a witness among the terms: an `exists` over a datatype in an
// assertion is rejected (exit 4) even when the program mentions one, `Cons(x, l)` here.
// (Was regression test dt_exists, which Automizer proved; strata verify: [nil] unknown,
// [given] passes.)
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(x : int, l : List) {
  assert [given]: exists k : List :: k == Cons(x, l) && List..head!(k) == x;
};
