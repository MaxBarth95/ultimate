function g(n: int): int;

procedure {:strata_generated} {:strata_termination} lemma$f_terminates_0()
{
  assert {:label "f_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure {:strata_generated} {:strata_termination} lemma$f_terminates_1()
{
  assert {:label "f_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function {:strata_rec} f(n: int): int;
axiom {:strata_rec_def "f"} (forall n: int :: f(n) == if (n <= 0) then g(n) else f(n - 1));

procedure P()
{
  assert {:label "f2"} f(2) == g(0);
}

axiom {:strata_rec_no_value "the value of `f` at ground arguments: Strata's evaluator stops at `g(0)` (an uninterpreted function, a violated precondition of a call inside, or more than 20000 nested calls)"} f(2) == f(2);
