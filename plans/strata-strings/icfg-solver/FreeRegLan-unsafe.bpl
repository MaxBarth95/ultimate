//#Unsafe
type {:builtin "String"} string;
type {:builtin "RegLan"} reglan;
function {:builtin "str.in_re"} inRe(s : string, r : reglan) returns (bool);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);

procedure main() {
	var s : string;
	var r : reglan;
	havoc r;
	assume inRe(s, r);
	assume s == fromCode(97);
	assert inRe(fromCode(98), r);
}
