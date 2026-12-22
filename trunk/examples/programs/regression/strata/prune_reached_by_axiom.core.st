//#Unknown
//#Result: overapproximation of string operation Str.Length in an axiom
program Core;

// An axiom that mentions a reached function is kept, and then reaches what it mentions
// (pruning.md, part 1): `len` is reached from `Main`, the axiom `len_name` mentions it, so `name`
// and its string are reached too. Strings are over-approximated (OVERAPPROX.md): `Str.Length` is
// uninterpreted, so `len(n)` may be negative and the counterexample is reported as unknown
// because of the axiom (with over-approximation off, the plugin rejects the strings).
// strata verify: [len_pos] passes.
function len(x : int) : int;
function name(x : int) : string;
axiom [len_name]: forall x : int :: len(x) == str.len(name(x));

procedure Main(n : int)
{
  assert [len_pos]: int.ge(len(n), 0);
};
