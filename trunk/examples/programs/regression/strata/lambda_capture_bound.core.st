//#Safe
program Core;

// A lambda under a quantifier that captures the bound variable, applied directly: beta-reduction
// substitutes both the capture and the argument.
// strata verify: [ok] pass. Same verdict.
procedure P() {
  assert [ok]: forall k : int :: (fun z : int => int.mul(z, k))(2) == int.add(k, k);
};
