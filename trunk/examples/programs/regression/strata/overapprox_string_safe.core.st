//#Safe
program Core;

// Strings are over-approximated (OVERAPPROX.md): `string` is an uninterpreted sort, each string
// operation an uninterpreted function. That keeps what holds for every function: distinct
// literals are distinct, and an operation applied to equal arguments gives equal results.
// strata verify: all four pass. Same verdict.
procedure P(s : string) {
  var a : string := "ab";
  var b : string := "abc";
  assert [lits_distinct]: a != b;
  assert [lits_equal]: a == "ab";
  var t : string := str.concat(s, a);
  var u : string := str.concat(s, "ab");
  assert [same_args]: t == u;
  assert [same_len]: str.len(t) == str.len(u);
};
