function {:builtin "bvsub"} $bvsub8($x: bv8, $y: bv8): bv8;
function {:builtin "bvneg"} $bvneg8($x: bv8): bv8;
function {:builtin "bvmul"} $bvmul8($x: bv8, $y: bv8): bv8;
function {:builtin "bvadd"} $bvadd8($x: bv8, $y: bv8): bv8;
function {:builtin "bvudiv"} $bvudiv8($x: bv8, $y: bv8): bv8;
function {:builtin "bvurem"} $bvurem8($x: bv8, $y: bv8): bv8;
function {:builtin "bvand"} $bvand8($x: bv8, $y: bv8): bv8;
function {:builtin "bvsdiv"} $bvsdiv8($x: bv8, $y: bv8): bv8;
function {:builtin "bvsrem"} $bvsrem8($x: bv8, $y: bv8): bv8;
function {:builtin "bvxor"} $bvxor8($x: bv8, $y: bv8): bv8;
function {:builtin "bvor"} $bvor8($x: bv8, $y: bv8): bv8;
function {:builtin "bvlshr"} $bvlshr8($x: bv8, $y: bv8): bv8;
function {:builtin "bvashr"} $bvashr8($x: bv8, $y: bv8): bv8;
function {:builtin "bvshl"} $bvshl8($x: bv8, $y: bv8): bv8;
function {:builtin "bvnot"} $bvnot8($x: bv8): bv8;
function {:builtin "bvult"} $bvult8($x: bv8, $y: bv8): bool;
function {:builtin "bvule"} $bvule8($x: bv8, $y: bv8): bool;
function {:builtin "bvugt"} $bvugt8($x: bv8, $y: bv8): bool;
function {:builtin "bvuge"} $bvuge8($x: bv8, $y: bv8): bool;
function {:builtin "bvslt"} $bvslt8($x: bv8, $y: bv8): bool;
function {:builtin "bvsle"} $bvsle8($x: bv8, $y: bv8): bool;
function {:builtin "bvsgt"} $bvsgt8($x: bv8, $y: bv8): bool;
function {:builtin "bvsge"} $bvsge8($x: bv8, $y: bv8): bool;
function $bvSAddOverflow8($x: bv8, $y: bv8): bool { ($bvslt8($x, 0bv8) == $bvslt8($y, 0bv8)) && ($bvslt8($bvadd8($x, $y), 0bv8) != $bvslt8($x, 0bv8)) }
function $bvSSubOverflow8($x: bv8, $y: bv8): bool { ($bvslt8($x, 0bv8) != $bvslt8($y, 0bv8)) && ($bvslt8($bvsub8($x, $y), 0bv8) != $bvslt8($x, 0bv8)) }
function {:builtin "sign_extend"} {:indices 8} $sign_extend8($x: bv8): bv16;
function {:builtin "bvmul"} $bvmul16($x: bv16, $y: bv16): bv16;
function {:builtin "bvsle"} $bvsle16($x: bv16, $y: bv16): bool;
function $bvSMulOverflow8($x: bv8, $y: bv8): bool { !($bvsle16(65408bv16, $bvmul16($sign_extend8($x), $sign_extend8($y))) && $bvsle16($bvmul16($sign_extend8($x), $sign_extend8($y)), 127bv16)) }
function $bvSNegOverflow8($x: bv8): bool { $x == 128bv8 }
function $bvSDivOverflow8($x: bv8, $y: bv8): bool { $x == 128bv8 && $y == 255bv8 }
function $bvUAddOverflow8($x: bv8, $y: bv8): bool { $bvult8($bvadd8($x, $y), $x) }
function $bvUSubOverflow8($x: bv8, $y: bv8): bool { $bvult8($x, $y) }
function {:builtin "zero_extend"} {:indices 8} $zero_extend8($x: bv8): bv16;
function {:builtin "bvugt"} $bvugt16($x: bv16, $y: bv16): bool;
function $bvUMulOverflow8($x: bv8, $y: bv8): bool { $bvugt16($bvmul16($zero_extend8($x), $zero_extend8($y)), 255bv16) }
function $bvUNegOverflow8($x: bv8): bool { $x != 0bv8 }
function {:builtin "bvslt"} $bvslt32($x: bv32, $y: bv32): bool;
function {:builtin "bvadd"} $bvadd32($x: bv32, $y: bv32): bv32;
function $bvSAddOverflow32($x: bv32, $y: bv32): bool { ($bvslt32($x, 0bv32) == $bvslt32($y, 0bv32)) && ($bvslt32($bvadd32($x, $y), 0bv32) != $bvslt32($x, 0bv32)) }
function {:builtin "bv2nat"} $bv2nat32($x: bv32): int;

procedure P(x: bv8, y: bv8, w: bv32)
{
  var a: bv8;
  var d: bv8;
  var s: bv8;
  var n: bv8;
  var c: bv16;
  var l: bv8;
  var t: bv1;
  var v: bv32;
  var k: int;
  a := $bvadd8($bvsub8(x, y), $bvmul8(x, $bvneg8(y)));
  d := $bvor8($bvand8($bvudiv8(x, y), $bvurem8(x, y)), $bvxor8($bvsdiv8(x, y), $bvsrem8(x, y)));
  s := $bvshl8($bvlshr8(x, 1bv8), $bvashr8(y, 2bv8));
  n := $bvnot8(x);
  c := x ++ y;
  l := c[8:0];
  t := w[32:31];
  assert {:label "cmp"} (((((($bvult8(x, y) || $bvule8(y, x)) || $bvugt8(x, y)) || $bvuge8(x, y)) || $bvslt8(x, y)) || $bvsle8(x, y)) || $bvsgt8(x, y)) || $bvsge8(x, y);
  assert {:label "ovf"} (((((((($bvSAddOverflow8(x, y) || $bvSSubOverflow8(x, y)) || $bvSMulOverflow8(x, y)) || $bvSNegOverflow8(x)) || $bvSDivOverflow8(x, y)) || $bvUAddOverflow8(x, y)) || $bvUSubOverflow8(x, y)) || $bvUMulOverflow8(x, y)) || $bvUNegOverflow8(x)) || true;
  assert {:label "init_calls_Bv32.SafeAdd_0"} !$bvSAddOverflow32(w, 1bv32);
  v := $bvadd32(w, 1bv32);
  k := $bv2nat32(v);
}
