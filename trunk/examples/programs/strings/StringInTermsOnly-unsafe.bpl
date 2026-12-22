//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings only inside terms: no variable, constant or declared function has a string sort, so
// only the formulas of the trace use the theory.
type {:builtin "String"} string;
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);

procedure main() {
	var k, n : int;
	n := len(fromCode(k));
	assert n == 1;
}
