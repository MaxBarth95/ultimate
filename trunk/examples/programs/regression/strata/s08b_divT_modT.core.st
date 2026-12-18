//#Safe
program Core;

// Twin of study s08b, true claims only: int.divT and int.modT truncate (study E5). The exporter
// writes functions $divT and $modT with Strata's SMT definition, so modT(a, 0) = a.
// strata verify: all 5 pass. Same verdict.
procedure P(a : int) {
  assert [divT_neg_pos]: int.divT(int.neg(7), 2) == int.neg(3);
  assert [modT_neg_pos]: int.modT(int.neg(7), 2) == int.neg(1);
  assert [divT_pos_neg]: int.divT(7, int.neg(2)) == int.neg(3);
  assert [modT_pos_neg]: int.modT(7, int.neg(2)) == 1;
  assert [modT_zero]: int.modT(a, 0) == a;
};
