const c1: int;
const c2: int;

procedure Before()
{
  assert {:label "before_distinct"} c1 != c2;
}

axiom {:strata_distinct} c1 != c2;

procedure After()
{
  assert {:label "after_distinct"} c1 != c2;
}
