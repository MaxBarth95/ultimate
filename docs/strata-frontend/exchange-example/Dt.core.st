program Core;

datatype List { Nil(), Cons(head : int, tail : List) };

rec function len (@[cases] xs : List) : int
{ if List..isNil(xs) then 0 else int.add(1, len(List..tail!(xs))) };

procedure P(x : int, b : bv W8, m : Map int int) {
  var l : List := Cons(x, Nil());
  assert [is_cons]: List..isCons(l);
  assert [head_x]: List..head!(l) == x;
  assert [len2]: len(Cons(1, Cons(2, Nil()))) == 2;
  assert [smod]: bv8.sMod(b, bv{8}(3)) == bv8.sMod(b, bv{8}(3));
  assert [divT]: int.divT(int.neg(7), 2) == int.neg(3);
  assert [upd]: (m[1 := 5])[1] == 5;
};
