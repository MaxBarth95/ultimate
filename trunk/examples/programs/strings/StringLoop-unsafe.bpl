//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: a string built in a loop.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);

procedure main() {
	var s : string;
	var i, n : int;
	assume n >= 0;
	// fromCode(-1) is the empty string, fromCode(97) is "a"
	s := fromCode(-1);
	i := 0;
	while (i < n) {
		s := concat(s, fromCode(97));
		i := i + 1;
	}
	assert len(s) != 3;
}
