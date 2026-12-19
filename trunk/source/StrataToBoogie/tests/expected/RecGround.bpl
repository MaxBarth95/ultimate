procedure lemma$fib_terminates_0()
{
  assert {:label "fib_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$fib_terminates_1()
{
  assert {:label "fib_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> ((n$q0 - 1) < n$q0)));
}

procedure lemma$fib_terminates_2()
{
  assert {:label "fib_terminates_2"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 2))));
}

procedure lemma$fib_terminates_3()
{
  assert {:label "fib_terminates_3"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> ((n$q0 - 2) < n$q0)));
}

function fib(n: int): int;

procedure lemma$sum_terminates_0()
{
  assert {:label "sum_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$sum_terminates_1()
{
  assert {:label "sum_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function sum(n: int): int;
const f10: int;
axiom f10 == fib(10);
const twiceSum3: int;
axiom twiceSum3 == (2 * sum(3));

procedure P()
{
  assert {:label "fib14"} fib(14) == 377;
  assert {:label "sum5"} sum(2 + 3) == 15;
  assert {:label "nested"} sum(fib(4)) == 6;
  assert {:label "cst"} f10 == 55;
  assert {:label "quant"} (forall x$q0: int :: ((x$q0 > fib(5)) ==> (x$q0 > 5)));
  assert {:label "body"} twiceSum3 == 12;
}

axiom fib(10) == 55;
axiom sum(3) == 6;
axiom fib(14) == 377;
axiom sum(2 + 3) == 15;
axiom fib(4) == 3;
axiom sum(fib(4)) == 6;
axiom fib(5) == 5;
