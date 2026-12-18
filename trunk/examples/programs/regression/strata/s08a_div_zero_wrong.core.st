//#Unsafe
program Core;

// Twin of study s08a, false claim: division by zero is unspecified, not 0.
// strata verify: [div_zero_is_zero] fail. Same verdict.
procedure Zero(a : int) {
  assert [div_zero_is_zero]: int.div(a, 0) == 0;
};
