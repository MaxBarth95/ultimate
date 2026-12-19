procedure {:strata_generated} {:strata_termination} lemma$fib_terminates_0()
{
  assert {:label "fib_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 1))));
}

procedure {:strata_generated} {:strata_termination} lemma$fib_terminates_1()
{
  assert {:label "fib_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> ((n$q0 - 1) < n$q0)));
}

procedure {:strata_generated} {:strata_termination} lemma$fib_terminates_2()
{
  assert {:label "fib_terminates_2"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 2))));
}

procedure {:strata_generated} {:strata_termination} lemma$fib_terminates_3()
{
  assert {:label "fib_terminates_3"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> ((n$q0 - 2) < n$q0)));
}

function {:strata_rec} fib(n: int): int;
axiom {:strata_rec_def "fib"} (forall n: int :: fib(n) == if (n <= 1) then n else (fib(n - 1) + fib(n - 2)));

procedure {:strata_generated} {:strata_termination} lemma$sum_terminates_0()
{
  assert {:label "sum_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure {:strata_generated} {:strata_termination} lemma$sum_terminates_1()
{
  assert {:label "sum_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function {:strata_rec} sum(n: int): int;
axiom {:strata_rec_def "sum"} (forall n: int :: sum(n) == if (n <= 0) then 0 else (n + sum(n - 1)));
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

axiom {:strata_rec_value} fib(10) == 55;
axiom {:strata_rec_value} sum(3) == 6;
axiom {:strata_rec_value} fib(14) == 377;
axiom {:strata_rec_value} sum(2 + 3) == 15;
axiom {:strata_rec_value} fib(4) == 3;
axiom {:strata_rec_value} sum(fib(4)) == 6;
axiom {:strata_rec_value} fib(5) == 5;
