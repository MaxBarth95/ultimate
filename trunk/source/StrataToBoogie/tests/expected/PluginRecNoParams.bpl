procedure {:strata_generated} {:strata_termination} lemma$c_terminates_0()
{
  assert {:label "c_terminates_0"} 0 <= 0;
}

procedure {:strata_generated} {:strata_termination} lemma$c_terminates_1()
{
  assert {:label "c_terminates_1"} 0 < 0;
}

function {:strata_rec} c(): int;
axiom {:strata_rec_def "c"} c() == c() + 1;

procedure P()
{
  assert {:label "one"} 1 == 1;
}
