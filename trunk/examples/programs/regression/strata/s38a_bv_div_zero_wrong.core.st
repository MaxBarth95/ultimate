//#Unsafe
program Core;

// Control for s38a: signed division of a negative value by zero is 1, not -1.
// strata verify: [sdiv0_neg_wrong] fail. Same verdict.
procedure P(x : bv W8) {
  assert [sdiv0_neg_wrong]: bv8.sLt(x, bv{8}(0)) ==> bv8.sDiv(x, bv{8}(0)) == bv{8}(255);
};
