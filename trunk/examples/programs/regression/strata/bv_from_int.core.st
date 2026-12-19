//#Safe
program Core;

// `as_bv8` is an uninterpreted function with an axiom that defines it through `bv2nat`
// (Ultimate's SMT layer has no `int2bv`). A false claim about it is unknown, not proved.
procedure Wrap(i : int)
{
  assert [wrap]: as_bv8(256) == bv{8}(0);
};
