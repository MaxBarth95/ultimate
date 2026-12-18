//#Unsafe
program Core;

// Control for s_real: real division is exact, not truncating.
// strata verify: [trunc] fail. Same verdict.
procedure P() {
  assert [trunc]: real.div(7.0, 2.0) == 3.0;
};
