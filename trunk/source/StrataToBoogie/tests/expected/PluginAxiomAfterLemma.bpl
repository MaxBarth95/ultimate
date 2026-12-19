const c: int;

procedure lemma$l()
{
  assert {:label "l"} c == 1;
}

axiom {:strata_axiom} c == 1;
