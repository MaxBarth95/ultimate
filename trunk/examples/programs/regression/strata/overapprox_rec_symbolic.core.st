//#Unknown
program Core;

// An application of a `rec` function to a variable is over-approximated (OVERAPPROX.md): `sum`
// stays an uninterpreted function, which could return values the real one never returns, so
// `sum(n) >= 0` gets a counterexample. It passes the flagged application and is reported as
// unknown, not as a violation. Until step 15 this program was rejected.
//#Result: overapproximation of rec function sum applied to non-ground arguments
// strata verify: [nonneg] fails although it holds (it needs induction), the termination checks
// pass.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
procedure P(n : int) {
  assert [nonneg]: int.ge(sum(n), 0);
};
