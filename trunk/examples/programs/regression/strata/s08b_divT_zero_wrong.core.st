//#Unsafe
program Core;

// Twin of study s08b, false claim: divT(a, 0) is unspecified, not 0.
// strata verify: [divT_zero_is_zero] fail. Same verdict.
procedure P(a : int) {
  assert [divT_zero_is_zero]: int.divT(a, 0) == 0;
};
