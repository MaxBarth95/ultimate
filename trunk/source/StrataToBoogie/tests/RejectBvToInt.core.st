program Core;

// bvN.toInt (signed conversion) is rejected (exit 4): no conversion besides bv2nat is known to
// work in Ultimate.
procedure P(x : bv W8) {
  assert [neg]: bv8.sLt(x, bv{8}(0)) ==> int.lt(bv8.toInt(x), 0);
};
