//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: concatenation, length, conversion from and to integers.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_int"} fromInt(i : int) returns (string);
function {:builtin "str.to_int"} toInt(s : string) returns (int);

procedure main() {
	var s, t : string;
	var i : int;
	assume 10 <= i && i < 100;
	s := fromInt(i);
	t := concat(s, s);
	assert len(t) == 4;
	assert toInt(s) == i;
	assert toInt(t) == 100 * i;
}
