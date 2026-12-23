//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: character codes, digits, replacement.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
function {:builtin "str.to_code"} toCode(s : string) returns (int);
function {:builtin "str.is_digit"} isDigit(s : string) returns (bool);
function {:builtin "str.contains"} contains(s : string, p : string) returns (bool);
function {:builtin "str.replace"} replace(s : string, p : string, r : string) returns (string);
function {:builtin "str.replace_all"} replaceAll(s : string, p : string, r : string) returns (string);

procedure main() {
	var c, s, t : string;
	var k : int;
	assume 47 <= k && k <= 57;
	c := fromCode(k);
	assert isDigit(c);
	assert toCode(c) == k;
	// fromCode(97) is "a", fromCode(98) is "b", fromCode(-1) is the empty string
	s := concat(c, fromCode(97));
	t := replaceAll(concat(s, s), c, fromCode(98));
	assert len(t) == 4;
	assert !contains(t, c);
	assert replace(s, c, fromCode(-1)) == fromCode(97);
}
