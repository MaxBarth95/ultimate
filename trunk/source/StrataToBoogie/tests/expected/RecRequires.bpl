procedure {:strata_generated} {:strata_termination} lemma$half_terminates_0()
{
  assert {:label "half_terminates_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 2)))));
}

procedure {:strata_generated} {:strata_termination} lemma$half_terminates_1()
{
  assert {:label "half_terminates_1"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> ((n$q0 - 2) < n$q0))));
}

procedure {:strata_generated} lemma$half_body_calls_half_0()
{
  assert {:label "half_body_calls_half_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> ((n$q0 - 2) >= 0))));
}

function half$24unguarded(n: int): int;
function {:strata_rec} half(n: int): int;
axiom {:strata_rec_def "half"} (forall n: int :: half(n) == if (n >= 0) then (if (n <= 1) then 0 else (1 + half(n - 2))) else half$24unguarded(n));

procedure Good()
{
  assert {:label "assert_h4_calls_half_0"} 4 >= 0;
  assert {:label "h4"} half(4) == 2;
}

procedure Bad() returns (r: int)
{
  assert {:label "set_r_calls_half_0"} (0 - 2) >= 0;
  r := half(0 - 2);
}

axiom {:strata_rec_value} half(4) == 2;
