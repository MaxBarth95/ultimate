//#Safe
program Core;

// Twin of study s38a: bit-vector division by zero has the SMT-LIB values.
// strata verify: all 5 pass. Same verdict.
procedure P(x : bv W8) {
  assert [udiv0]: bv8.uDiv(x, bv{8}(0)) == bv{8}(255);
  assert [umod0]: bv8.uMod(x, bv{8}(0)) == x;
  assert [sdiv0_neg]: bv8.sLt(x, bv{8}(0)) ==> bv8.sDiv(x, bv{8}(0)) == bv{8}(1);
  assert [sdiv0_nonneg]: bv8.sGe(x, bv{8}(0)) ==> bv8.sDiv(x, bv{8}(0)) == bv{8}(255);
  assert [smod0]: bv8.sMod(x, bv{8}(0)) == x;
};
