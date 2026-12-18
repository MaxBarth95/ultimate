program Core;

// Bit-vector operators as functions with {:builtin}; sMod is bvsrem; extract has Boogie's
// exclusive upper bound; overflow predicates have bodies; toUInt is bv2nat.
procedure P(x : bv W8, y : bv W8, w : bv W32) {
  var a : bv W8 := bv8.add(bv8.sub(x, y), bv8.mul(x, bv8.neg(y)));
  var d : bv W8 := bv8.or(bv8.and(bv8.uDiv(x, y), bv8.uMod(x, y)), bv8.xor(bv8.sDiv(x, y), bv8.sMod(x, y)));
  var s : bv W8 := bv8.shl(bv8.uShr(x, bv{8}(1)), bv8.sShr(y, bv{8}(2)));
  var n : bv W8 := bv8.not(x);
  var c : bv W16 := bvconcat{8}{8}(x, y);
  var l : bv W8 := bvextract{7}{0}{16}(c);
  var t : bv W1 := bvextract{31}{31}{32}(w);
  assert [cmp]: bv8.uLt(x, y) || bv8.uLe(y, x) || bv8.uGt(x, y) || bv8.uGe(x, y) || bv8.sLt(x, y) || bv8.sLe(x, y) || bv8.sGt(x, y) || bv8.sGe(x, y);
  assert [ovf]: bv8.sAddOverflow(x, y) || bv8.sSubOverflow(x, y) || bv8.sMulOverflow(x, y) || bv8.sNegOverflow(x) || bv8.sDivOverflow(x, y) || bv8.uAddOverflow(x, y) || bv8.uSubOverflow(x, y) || bv8.uMulOverflow(x, y) || bv8.uNegOverflow(x) || true;
  var v : bv W32 := bv32.safeAdd(w, bv{32}(1));
  var k : int := bv32.toUInt(v);
};
