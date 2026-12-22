//#Unsupported
//#Result: unsupported: operation `Str.Length` (strings are not supported)
//#Result: unsupported: type `string` (strings are not supported)
program Core;

// An axiom that mentions a reached function is kept, and then reaches what it mentions
// (pruning.md, part 1): `len` is reached from `Main`, the axiom `len_name` mentions it, so `name`
// and its string are reached too, and the plugin rejects them.
function len(x : int) : int;
function name(x : int) : string;
axiom [len_name]: forall x : int :: len(x) == str.len(name(x));

procedure Main(n : int)
{
  assert [len_pos]: int.ge(len(n), 0);
};
