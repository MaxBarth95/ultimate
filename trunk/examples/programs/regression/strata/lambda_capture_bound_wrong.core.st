//#Unsafe
program Core;

// Wrong twin of lambda_capture_bound.
//#Result: assertion wrong can be violated
// strata verify: [wrong] fail. Same verdict.
procedure P() {
  assert [wrong]: forall k : int :: (fun z : int => int.mul(z, k))(2) == int.add(k, 1);
};
