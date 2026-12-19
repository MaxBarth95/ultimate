procedure {:strata_generated} lemma$wf_body_calls_Int$2ESafeDiv_0()
{
  assert {:label "wf_body_calls_Int.SafeDiv_0"} (forall x$q0: int :: (forall y$q1: int :: ((y$q1 != 0) ==> (y$q1 != 0))));
}

function wf(x: int, y: int): int { x / y }
axiom {:strata_axiom} wf(4, 2) == 2;

procedure P()
{
}
