//#Unsafe
program Core;

// Safe bit-vector operators: bv8.safeAdd checks for signed overflow (Strata's precondElim).
// strata verify: [init_calls_Bv8.SafeAdd_0] fail. Same verdict.
procedure P(x : bv W8) {
  var y : bv W8 := bv8.safeAdd(x, bv{8}(1));
};
