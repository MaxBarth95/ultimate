type {:strata_type "string"} string;
const {:strata_string "smt", 97, 34, 98, 92, 99, 10} $lit1: string;
function {:strata_op "Str.Concat"} $strata$Str$2EConcat($x0: string, $x1: string): string;
function {:strata_op "Str.Length"} $strata$Str$2ELength($x0: string): int;
const {:strata_string "smt", 97, 98} $lit2: string;
type {:strata_type "regex"} regex;
function {:strata_op "Str.ToRegEx"} $strata$Str$2EToRegEx($x0: string): regex;
function {:strata_op "Re.Star"} $strata$Re$2EStar($x0: regex): regex;
function {:strata_op "Str.InRegEx"} $strata$Str$2EInRegEx($x0: string, $x1: regex): bool;

procedure P(s: string)
{
  var t: string;
  t := $strata$Str$2EConcat(s, $lit1);
  assert {:label "len"} $strata$Str$2ELength(t) >= 5;
  assert {:label "re"} $strata$Str$2EInRegEx($lit2, $strata$Re$2EStar($strata$Str$2EToRegEx($lit2)));
}
