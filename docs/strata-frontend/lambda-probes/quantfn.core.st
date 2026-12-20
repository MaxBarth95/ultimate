program Core;
procedure P() {
  assert [a]: forall g : int -> int :: g(0) == g(0);
  assert [b]: exists g : int -> int :: g(0) == 5;
};
