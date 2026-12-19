program Core;

// Ground applications of `rec` functions: the exporter computes each value with Strata's
// evaluator and states it as an axiom at the end of the output. Covered: literals, an
// argument that evaluates to a value (`int.add(2, 3)`), a nested application, an application
// in a quantifier's body, in a constant's value and in the body of a function.
rec function fib (n : int) : int
  decreases n
{ if int.le(n, 1) then n else int.add(fib(int.sub(n, 1)), fib(int.sub(n, 2))) };
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
const f10 : int := fib(10);
function twiceSum3() : int { int.mul(2, sum(3)) }
procedure P() {
  assert [fib14]: fib(14) == 377;
  assert [sum5]: sum(int.add(2, 3)) == 15;
  assert [nested]: sum(fib(4)) == 6;
  assert [cst]: f10 == 55;
  assert [quant]: forall x : int :: int.gt(x, fib(5)) ==> int.gt(x, 5);
  assert [body]: twiceSum3() == 12;
};
