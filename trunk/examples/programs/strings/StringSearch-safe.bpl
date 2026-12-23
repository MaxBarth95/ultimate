//#Safe
// Date: 2026-12-22
// The SMT-LIB theory of strings through builtin functions: characters, substrings, prefixes, suffixes, search.
type {:builtin "String"} string;
function {:builtin "str.++"} concat(a : string, b : string) returns (string);
function {:builtin "str.len"} len(a : string) returns (int);
function {:builtin "str.from_code"} fromCode(i : int) returns (string);
function {:builtin "str.at"} at(s : string, i : int) returns (string);
function {:builtin "str.substr"} substr(s : string, i : int, n : int) returns (string);
function {:builtin "str.prefixof"} prefixof(p : string, s : string) returns (bool);
function {:builtin "str.suffixof"} suffixof(p : string, s : string) returns (bool);
function {:builtin "str.contains"} contains(s : string, p : string) returns (bool);
function {:builtin "str.indexof"} indexof(s : string, p : string, i : int) returns (int);

procedure main() {
	var s, p : string;
	assume len(s) >= 3;
	p := substr(s, 0, 2);
	assert prefixof(p, s);
	assert len(at(s, 2)) == 1;
	assert contains(s, at(s, 2));
	assert indexof(s, p, 0) == 0;
	assert suffixof(substr(s, 1, len(s) - 1), s);
}
