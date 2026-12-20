program Core;
procedure P() {
  assert [wrong]: forall k : int :: (fun z : int => int.mul(z, k))(2) == int.add(k, 1);
};
