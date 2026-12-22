//#Unknown
program Core;

// A symbolic application inside a function body, which Ultimate expands at each use, is
// over-approximated as well: the statement that applies `twice` is flagged. Until step 15 this
// program was rejected.
//#Result: overapproximation of rec function sum applied to non-ground arguments
// strata verify: [t2] fails although it holds (`sum(2)` is 3), the termination checks pass.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
function twice(n : int) : int { int.mul(2, sum(n)) }
procedure P() {
  assert [t2]: twice(2) == 6;
};
