function h(x: int): int;
function sq(x: int): int { x * x }
axiom {:strata_axiom} (forall i$q0: int :: { h(i$q0) } (h(i$q0) > 0));
axiom {:strata_axiom} (forall i$q0: int :: (forall j$q1: int :: { h(i$q0), h(j$q1) } ((h(i$q0) == h(j$q1)) ==> ((i$q0 == j$q1) || true))));

procedure P(m: [int]int)
{
  assume (forall i$q0: int :: { m[i$q0] } (m[i$q0] > 0));
  assert {:label "sq"} (forall i$q0: int :: (sq(i$q0) >= 0));
  assert {:label "ex"} (exists i$q0: int :: (exists j$q1: bool :: (j$q1 ==> (m[i$q0] > 0))));
}
