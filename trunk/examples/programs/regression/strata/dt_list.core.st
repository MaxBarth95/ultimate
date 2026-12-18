//#Safe
program Core;

// Recursive list: construction, nested selectors, a loop that builds and one that consumes a list.
// strata verify: all 15 goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure Build(n : int, out l : List)
spec {
  ensures [nonempty]: int.gt(n, 0) ==> List..isCons(l);
}
{
  var i : int := 0;
  l := Nil();
  while (int.lt(i, n))
    invariant (int.gt(i, 0) ==> List..isCons(l))
  {
    l := Cons(i, l);
    i := int.add(i, 1);
  }
};

procedure Consume(n : int) {
  var l : List;
  var s : int := 0;
  call Build(n, out l);
  if (int.gt(n, 0)) { assert [first]: List..isCons(l); }
  while (List..isCons(l)) {
    s := int.add(s, List..head(l));
    l := List..tail(l);
  }
  assert [empty]: List..isNil(l) && l == Nil();
};

procedure Nested(x : int) {
  var l : List := Cons(1, Cons(x, Nil()));
  assert [second]: List..head(List..tail(l)) == x;
  assert [end]: List..isNil(List..tail(List..tail(l)));
  assert [eta]: l == Cons(List..head(l), List..tail(l));
};
