//#Safe
program Core;

// A `rec` function applied to a variable stays an uninterpreted function (OVERAPPROX.md), with the
// values of its ground applications. That is enough here: `sum(n)` equals `sum(3)` because `n` is 3.
// strata verify: [same] fails although it holds (Strata unfolds only the ground call), [ground] and
// the termination checks pass. Ultimate is stronger here.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
procedure P(n : int)
spec {
  requires [three]: n == 3;
} {
  assert [same]: sum(n) == sum(3);
  assert [ground]: sum(3) == 6;
};
