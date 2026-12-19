type {:strata_type "Set"} Set $a0;
function {:strata_op "Set.insert"} $strata$Set$2Einsert<a>($x0: Set a, $x1: a): Set a;
function {:strata_op "Set.contains"} $strata$Set$2Econtains<a>($x0: Set a, $x1: a): bool;

procedure P(s: Set int)
{
  assert {:label "mem"} $strata$Set$2Econtains($strata$Set$2Einsert(s, 1), 1);
}
