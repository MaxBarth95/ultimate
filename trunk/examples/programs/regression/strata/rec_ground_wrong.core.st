//#Unsafe
program Core;

// Control: a wrong claim about a ground application. The stated value `fib(10) == 55` refutes
// the claim `fib(10) == 56`.
//#Result: assertion fib10 can be violated
// strata verify: [fib_terminates_0..3] pass, [fib10] fails. Same verdict.
rec function fib (n : int) : int
  decreases n
{ if int.le(n, 1) then n else int.add(fib(int.sub(n, 1)), fib(int.sub(n, 2))) };
procedure P() { assert [fib10]: fib(10) == 56; };
