procedure lemma$half_terminates_0()
{
  assert {:label "half_terminates_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 2)))));
}

procedure lemma$half_terminates_1()
{
  assert {:label "half_terminates_1"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> ((n$q0 - 2) < n$q0))));
}

procedure lemma$half_body_calls_half_0()
{
  assert {:label "half_body_calls_half_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((!(n$q0 <= 1)) ==> ((n$q0 - 2) >= 0))));
}

function half$24unguarded(n: int): int;
function half(n: int): int;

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

axiom half(4) == 2;
