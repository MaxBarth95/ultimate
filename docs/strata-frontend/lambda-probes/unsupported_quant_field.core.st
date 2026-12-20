program Core;
datatype Box { MkBox(fn : int -> int) };
procedure P() {
  assert [a]: forall b : Box :: Box..fn(b) == Box..fn(b);
};
