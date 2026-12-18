//#Safe
program Core;

// Safe bit-vector operators whose checks hold, overflow predicates and bv8.toUInt (bv2nat).
// strata verify: all checks pass. Same verdict.
procedure P(x : bv W8) {
  assume [small]: bv8.sLt(x, bv{8}(100)) && bv8.sGt(x, bv{8}(0));
  var y : bv W8 := bv8.safeAdd(x, bv{8}(1));
  var z : bv W8 := bv8.safeMul(y, bv{8}(1));
  assert [ovf]: bv8.sAddOverflow(bv{8}(127), bv{8}(1));
  assert [movf]: bv8.sMulOverflow(bv{8}(64), bv{8}(2)) && !bv8.uMulOverflow(bv{8}(64), bv{8}(2));
  assert [uint]: bv8.toUInt(bv{8}(255)) == 255;
  assert [pos]: int.gt(bv8.toUInt(y), 1);
};
