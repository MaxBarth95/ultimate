//#Unsafe
program Core;

// Wrong twin of dt_term_lambda.
//#Result: assertion wrong can be violated
// strata verify: [wrong] fails. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure L() {
  assert [wrong]: (fun z : int => Point..x(MkPoint(z, 0)))(3) == 4;
};
