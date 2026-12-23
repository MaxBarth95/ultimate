//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: values with a quote, a backslash, a character outside
// ASCII and one above the Basic Multilingual Plane, which a counterexample must show exactly.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);

procedure main() {
	var s, t : string;
	// 34 is the quote, 92 the backslash, 233 is e with acute accent, 128512 is U+1F600
	s := concat(concat(fromCode(34), fromCode(92)), concat(fromCode(233), fromCode(128512)));
	assume len(t) == 1;
	assert len(concat(s, t)) != 5;
}
