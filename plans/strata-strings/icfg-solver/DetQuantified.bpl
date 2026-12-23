type {:builtin "String"} string;
type {:builtin "RegLan"} reglan;
function {:builtin "str.in_re"} inRe(s : string, r : reglan) returns (bool);
function {:builtin "str.to_re"} toRe(s : string) returns (reglan);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
axiom (forall r : reglan :: inRe(fromCode(97), r) || !inRe(fromCode(97), r));
procedure main() { var s : string; assume inRe(s, toRe(fromCode(97))); assert s == fromCode(97); }
