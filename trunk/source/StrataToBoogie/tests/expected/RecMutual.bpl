procedure lemma$even_terminates_0()
{
  assert {:label "even_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$even_terminates_1()
{
  assert {:label "even_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

procedure lemma$odd_terminates_0()
{
  assert {:label "odd_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$odd_terminates_1()
{
  assert {:label "odd_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function even(n: int): bool;
function odd(n: int): bool;

procedure P()
{
  assert {:label "e10"} even(10);
  assert {:label "o7"} odd(7);
  assert {:label "not_e3"} !even(3);
}

axiom even(10) == true;
axiom odd(7) == true;
axiom even(3) == false;
