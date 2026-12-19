program Core;

// `bv8.toInt` (signed) is a helper function with a body over `bv2nat`; `as_bv8` an uninterpreted
// function with an axiom that defines it through `bv2nat`.
procedure Signed(x : bv W8)
{
  assert [neg]: bv8.sLt(x, bv{8}(0)) ==> int.lt(bv8.toInt(x), 0);
  assert [range]: int.le(int.neg(128), bv8.toInt(x)) && int.le(bv8.toInt(x), 127);
};

procedure Wrap(i : int)
{
  var b : bv W8 := as_bv8(i);
  assert [wrap]: as_bv8(256) == bv{8}(0);
  assert [roundtrip]: bv8.toUInt(as_bv8(int.add(i, 256))) == bv8.toUInt(b);
};
