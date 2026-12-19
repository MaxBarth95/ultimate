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
function twice(n: int): int { 2 * sum(n) }

procedure P()
{
  assert {:label "t2"} twice(2) == 6;
}
