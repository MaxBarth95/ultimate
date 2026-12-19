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

procedure P()
{
  assert {:label "big"} fib(40) > 0;
}

axiom {:strata_rec_no_value "the value of `fib` at ground arguments: Strata's evaluator does not reach it within 1000000 steps"} fib(40) == fib(40);
