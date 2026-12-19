program Core;

// An application of a `rec` function to a variable is rejected: the uninterpreted `sum` could
// return values the real one never returns (`sum(n) >= 0` would get a counterexample).
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
procedure P(n : int) {
  assert [nonneg]: int.ge(sum(n), 0);
};
