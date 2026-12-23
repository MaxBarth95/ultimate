type {:builtin "String"} string;
type {:builtin "RegLan"} reglan;
function {:builtin "str.in_re"} inRe(s : string, r : reglan) returns (bool);
function {:builtin "str.to_re"} toRe(s : string) returns (reglan);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
type R = reglan;
procedure main() { var r : R; var s : string; assume inRe(s, r); assert true; }
