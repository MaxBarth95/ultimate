//#Safe
program Core;

// Study S4: a guarded selector, and the unchecked `List..head!`.
// strata verify: all 4 goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(b : bool, l : List) {
  var h : int := 0;
  if (List..isCons(l)) { h := List..head(l); }
  var g : int := List..head!(l);
  assert [same]: List..isCons(l) ==> h == g;
  assert [guarded]: List..isNil(l) || List..head(l) == g;
};
