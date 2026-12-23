type {:builtin "String"} string;
type {:builtin "RegLan"} reglan;
function {:builtin "str.in_re"} inRe(s : string, r : reglan) returns (bool);
function {:builtin "str.to_re"} toRe(s : string) returns (reglan);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
procedure main() { var a : [int]reglan; var s : string; assume inRe(s, a[0]); assert true; }
