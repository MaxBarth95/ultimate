function {:builtin "bvslt"} $bvslt8($x: bv8, $y: bv8): bool;
function {:builtin "bv2nat"} $bv2nat8($x: bv8): int;
function $sbv2int8($x: bv8): int { if $x[8:7] == 1bv1 then $bv2nat8($x) - 256 else $bv2nat8($x) }
function $int2bv8($x: int): bv8;
axiom (forall $x: int :: { $int2bv8($x) } $bv2nat8($int2bv8($x)) == $x % 256);

procedure Signed(x: bv8)
{
  assert {:label "neg"} $bvslt8(x, 0bv8) ==> ($sbv2int8(x) < 0);
  assert {:label "range"} ((-128) <= $sbv2int8(x)) && ($sbv2int8(x) <= 127);
}

procedure Wrap(i: int)
{
  var b: bv8;
  b := $int2bv8(i);
  assert {:label "wrap"} $int2bv8(256) == 0bv8;
  assert {:label "roundtrip"} $bv2nat8($int2bv8(i + 256)) == $bv2nat8(b);
}
