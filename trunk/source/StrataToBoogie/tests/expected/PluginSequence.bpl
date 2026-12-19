type {:strata_type "Sequence"} Sequence $a0;
function {:strata_op "Sequence.empty"} $strata$Sequence$2Eempty<a>(): Sequence a;
function {:strata_op "Sequence.length"} $strata$Sequence$2Elength<a>($x0: Sequence a): int;

procedure P()
{
  var s: Sequence int;
  s := $strata$Sequence$2Eempty();
  assert {:label "len"} $strata$Sequence$2Elength(s) == 0;
}
