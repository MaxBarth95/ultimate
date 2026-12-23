//#Unsafe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: an uninterpreted function with a quantified axiom, and an
// array of strings.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);

function weight(s : string) returns (int);
axiom (forall x : string :: weight(x) >= len(x));

procedure main() {
	var s : string;
	var a : [int]string;
	assume len(s) == 5;
	assert weight(s) >= 5;
	a[0] := concat(s, fromCode(97));
	assert weight(a[0]) >= 7;
}
