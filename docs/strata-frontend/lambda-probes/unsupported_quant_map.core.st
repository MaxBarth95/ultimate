program Core;
procedure P() {
  assert [a]: forall m : Map int (int -> int) :: m[0] == m[0];
};
