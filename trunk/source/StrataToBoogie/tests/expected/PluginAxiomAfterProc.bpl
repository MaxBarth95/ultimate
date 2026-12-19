function f(x: int): int;

procedure Before()
{
  assert {:label "before_axiom"} f(0) == 1;
}

axiom {:strata_axiom} f(0) == 1;

procedure After()
{
  assert {:label "after_axiom"} f(0) == 1;
}
