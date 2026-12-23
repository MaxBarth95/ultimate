//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: the lexicographic order.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
function {:builtin "str.<"} lt(a : string, b : string) returns (bool);
function {:builtin "str.<="} le(a : string, b : string) returns (bool);

procedure main() {
	var a, b : string;
	assume lt(a, b);
	assert le(a, b);
	assert a != b;
	assert !lt(b, a);
	assert lt(concat(a, fromCode(97)), b);
}
