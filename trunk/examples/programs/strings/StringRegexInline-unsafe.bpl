//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: regular expressions as terms only, without a variable
// of sort RegLan (so cvc5 can be the solver of the ICFG).
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
type {:builtin "RegLan"} reglan;
function {:builtin "str.at"} at(s : string, i : int) returns (string);
function {:builtin "str.is_digit"} isDigit(s : string) returns (bool);
function {:builtin "str.in_re"} inRe(s : string, r : reglan) returns (bool);
function {:builtin "str.to_re"} toRe(s : string) returns (reglan);
function {:builtin "re.*"} star(r : reglan) returns (reglan);
function {:builtin "re.+"} plus(r : reglan) returns (reglan);
function {:builtin "re.++"} concatRe(r1 : reglan, r2 : reglan) returns (reglan);
function {:builtin "re.union"} union(r1 : reglan, r2 : reglan) returns (reglan);
function {:builtin "re.opt"} opt(r : reglan) returns (reglan);
function {:builtin "re.comp"} comp(r : reglan) returns (reglan);
function {:builtin "re.range"} range(a : string, b : string) returns (reglan);
function {:builtin "re.loop"} {:indices 1, 3} loop1to3(r : reglan) returns (reglan);

procedure main() {
	var s : string;
	// fromCode(48) is "0", fromCode(57) is "9", fromCode(97) is "a", fromCode(45) is "-"
	assume inRe(s, plus(range(fromCode(48), fromCode(57))));
	assert len(s) >= 1;
	assert isDigit(at(s, 0));
	assert inRe(s, star(union(range(fromCode(48), fromCode(57)), toRe(fromCode(97)))));
	assert !inRe(s, comp(star(range(fromCode(48), fromCode(57)))));
	assert inRe(concat(fromCode(45), s), concatRe(opt(toRe(fromCode(45))), plus(range(fromCode(48), fromCode(57)))));
	assume len(s) <= 4;
	assert inRe(s, loop1to3(range(fromCode(48), fromCode(57))));
}
