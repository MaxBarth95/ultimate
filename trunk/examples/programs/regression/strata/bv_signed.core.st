//#Safe
program Core;

// `bv8.toInt`, the signed value, is a helper function with a body over `bv2nat`.
procedure Signed(x : bv W8)
{
  assert [neg]: bv8.sLt(x, bv{8}(0)) ==> int.lt(bv8.toInt(x), 0);
  assert [range]: int.le(int.neg(128), bv8.toInt(x)) && int.le(bv8.toInt(x), 127);
};
