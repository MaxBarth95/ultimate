//#Unsafe
program Core;

// A string operation on one branch, a violation on the other: the counterexample does not pass
// the over-approximated operation, so it is reported as a violation.
//#Result: assertion wrong can be violated
// strata verify: [wrong] fails, [t_self] passes. Same verdict.
procedure P(c : bool, s : string, x : int) {
  if (c) {
    var t : string := str.concat(s, "a");
    assert [t_self]: t == t;
  } else {
    assert [wrong]: x == 1;
  }
};
