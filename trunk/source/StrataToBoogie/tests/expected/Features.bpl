procedure Inc(x: int, c$in: int) returns (c: int, d: int)
  free requires c$in >= 0;
  requires x >= 0;
  ensures c == (c$in + x);
  ensures d >= 0;
{
  c := c$in;
  c := c + x;
  d := c;
}

procedure Abs(x: int) returns (r: int)
  ensures r >= 0;
  ensures (r == x) || (r == (-x));
{
  r := if (x < 0) then (-x) else x;
}

procedure Main(n: int) returns (s: int)
  requires n >= 0;
  ensures s >= 0;
{
  var c: int;
  var d: int;
  var k: int;
  var $dec1: int;
  var t: int;
  var u: bool;
  var u$v2: int;
  c := 0;
  havoc d;
  havoc k;
  s := 0;
  k := 0;
  assume c >= 0;
  call c, d := Inc(n, c);
  assert {:label "c_is_n"} c == n;
  while (k < n)
    invariant s >= 0;
    invariant k <= n;
  {
    $dec1 := n - k;
    assert $dec1 >= 0;
    havoc t;
    if (*) {
      u := true;
      assume u;
    } else {
      u$v2 := k % 3;
      t := u$v2;
      s := s + t;
    }
    if (s > 1000) {
      goto outer$exit1;
    }
    k := k + 1;
    assert (n - k) < $dec1;
  }
outer$exit1:
  assert {:label "q"} (forall i$q0: int :: ((i$q0 >= 0) ==> ((i$q0 * i$q0) >= 0)));
  assert {:label "neg"} (((-7) / 2) == (-4)) <==> (((-7) % 2) == 1);
  assert {:label "assert_3"} s != (-1);
}
