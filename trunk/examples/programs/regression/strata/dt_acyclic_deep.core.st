//#Safe
program Core;

// Acyclicity through two constructors, through a selector, and across a mutual block.
// strata verify: all 6 goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };
datatype Forest { FNil(), FCons(first : Tree, rest : Forest) }
datatype Tree { Node(val : int, kids : Forest) };

procedure Depth2(l : List) { assert [depth2]: l != Cons(1, Cons(2, l)); };
procedure Tail(l : List) { assert [tail]: List..isCons(l) ==> List..tail(l) != l; };
procedure Mutual(t : Tree, f : Forest) {
  assert [mutual]: !(Tree..kids(t) == f && Forest..isFCons(f) && Forest..first(f) == t);
  assert [mutual2]: t != Node(0, FCons(t, FNil()));
};
