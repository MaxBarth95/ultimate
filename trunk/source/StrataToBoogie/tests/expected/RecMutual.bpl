procedure {:strata_generated} {:strata_termination} lemma$even_terminates_0()
{
  assert {:label "even_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure {:strata_generated} {:strata_termination} lemma$even_terminates_1()
{
  assert {:label "even_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

procedure {:strata_generated} {:strata_termination} lemma$odd_terminates_0()
{
  assert {:label "odd_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure {:strata_generated} {:strata_termination} lemma$odd_terminates_1()
{
  assert {:label "odd_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function {:strata_rec} even(n: int): bool;
function {:strata_rec} odd(n: int): bool;
axiom {:strata_rec_def "even"} (forall n: int :: even(n) == if (n <= 0) then true else odd(n - 1));
axiom {:strata_rec_def "odd"} (forall n: int :: odd(n) == if (n <= 0) then false else even(n - 1));

procedure P()
{
  assert {:label "e10"} even(10);
  assert {:label "o7"} odd(7);
  assert {:label "not_e3"} !even(3);
}

axiom {:strata_rec_value} even(10) == true;
axiom {:strata_rec_value} odd(7) == true;
axiom {:strata_rec_value} even(3) == false;
