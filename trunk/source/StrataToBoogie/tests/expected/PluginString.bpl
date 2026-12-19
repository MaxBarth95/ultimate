type {:strata_type "string"} string;
function {:strata_op "Str.Length"} $strata$Str$2ELength($x0: string): int;

procedure P(s: string)
{
  assert {:label "len"} $strata$Str$2ELength(s) >= 0;
}
