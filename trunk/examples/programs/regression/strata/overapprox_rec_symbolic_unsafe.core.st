//#Unsafe
program Core;

// A symbolic application on one branch, a violation on the other: the counterexample does not
// pass the over-approximated application, so it is reported as a violation.
//#Result: assertion wrong can be violated
// strata verify: [wrong] fails, the others pass. Same verdict.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
procedure P(c : bool, n : int, x : int) {
  if (c) {
    var s : int := sum(n);
    assert [s_self]: s == s;
  } else {
    assert [wrong]: x == 1;
  }
};
