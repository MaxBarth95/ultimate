//#Unsafe
program Core;

// Recursive list: a list built by a loop may be empty.
//#Result: assertion first can be violated
// strata verify: [first] unknown (the loop is cut without an invariant). Differs by design:
// Automizer iterates the loop (PLAN.md, execution semantics).
datatype List { Nil(), Cons(head : int, tail : List) };

procedure Build(n : int) {
  var i : int := 0;
  var l : List := Nil();
  while (int.lt(i, n)) {
    l := Cons(i, l);
    i := int.add(i, 1);
  }
  assert [first]: List..isCons(l);
};
