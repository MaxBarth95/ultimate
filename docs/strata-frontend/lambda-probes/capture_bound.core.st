program Core;
// A lambda under a quantifier, capturing the bound variable; applied directly, so it is beta-reduced.
procedure P() {
  assert [ok]: forall k : int :: (fun z : int => int.mul(z, k))(2) == int.add(k, k);
};
