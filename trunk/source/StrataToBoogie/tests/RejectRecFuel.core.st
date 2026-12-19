program Core;

// A ground application whose value Strata's evaluator does not reach within the exporter's
// budget of steps: rejected.
rec function fib (n : int) : int
  decreases n
{ if int.le(n, 1) then n else int.add(fib(int.sub(n, 1)), fib(int.sub(n, 2))) };
procedure P() {
  assert [big]: int.gt(fib(40), 0);
};
