function $abs($x: int): int { if $x >= 0 then $x else -$x }
function $divT($x: int, $y: int): int { if ($x >= 0 && $y >= 0) || ($x <= 0 && $y <= 0) then $abs($x) / $abs($y) else -($abs($x) / $abs($y)) }
function $modT($x: int, $y: int): int { if $y == 0 then $x else if $x >= 0 then $abs($x) % $abs($y) else -($abs($x) % $abs($y)) }

procedure P(a: int, b: int, r: real, s: real)
{
  var q: int;
  var m: int;
  var e: int;
  var t: int;
  var u: int;
  var x: real;
  var y: real;
  var z: real;
  q := $divT(a, b);
  m := $modT(a, -b);
  e := (a / 3) + (a % 3);
  assert {:label "init_calls_Int.SafeDivT_0"} 2 != 0;
  t := $divT(a, 2);
  assert {:label "init_calls_Int.SafeModT_0"} 2 != 0;
  u := $modT(a, 2);
  x := (r * 2.5) + (s - 0.125);
  y := x / (-(1.0 / 3.0));
  z := 7.0;
  assert {:label "cmp"} (((x <= x) && (x < (x + 1.0))) && (z >= 7.0)) && (z > 0.0);
  assert {:label "icmp"} (((a <= a) && (a >= a)) && (!(a < a))) && (!(a > a));
}
