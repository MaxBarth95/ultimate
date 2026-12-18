//#Unsafe
program Core;

// Control for s08b: divT(-7, 2) is -3, not the Euclidean -4 that / would give (study E5).
// strata verify: [divT_is_euclid] fail. Same verdict.
procedure P(a : int, b : int) {
  assume [args]: a == int.neg(7) && b == 2;
  assert [divT_is_euclid]: int.divT(a, b) == int.neg(4);
};
