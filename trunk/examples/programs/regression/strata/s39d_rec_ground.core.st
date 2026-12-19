//#Safe
program Core;

// Twin of study s39d with ground calls only: a `rec` function with an int measure. Its values
// at 1 and 6 are computed by the exporter; the symbolic call of s39d (`f(n)` after
// `assume n == 1`) is rejected (RejectRecSymbolic in the exporter's tests).
// strata verify: [f_terminates_0], [f_terminates_1], [f1_concrete], [f6] pass. Same verdict.
rec function f (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else f(int.sub(n, 1)) };
procedure Concrete() { assert [f1_concrete]: f(1) == 0; };
procedure Six(x : int) { assume [x6]: x == f(6); assert [f6]: x == 0; };
