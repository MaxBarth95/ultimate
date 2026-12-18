//#Safe
program Core;

// Twin of study s08a, true claims only: int.div and int.mod are SMT-LIB's Euclidean div and
// mod, which Boogie's / and % are too.
// strata verify: all 7 pass. Same verdict.
procedure P() {
  assert [div_neg_pos]: int.div(int.neg(7), 2) == int.neg(4);
  assert [mod_neg_pos]: int.mod(int.neg(7), 2) == 1;
  assert [div_pos_neg]: int.div(7, int.neg(2)) == int.neg(3);
  assert [mod_pos_neg]: int.mod(7, int.neg(2)) == 1;
  assert [div_neg_neg]: int.div(int.neg(7), int.neg(2)) == 4;
  assert [mod_neg_neg]: int.mod(int.neg(7), int.neg(2)) == 1;
};
procedure Zero(a : int, b : int) {
  assert [div_zero_functional]: a == b ==> int.div(a, 0) == int.div(b, 0);
};
