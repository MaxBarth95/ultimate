const limit: int;
axiom limit == 3;

procedure Inc(g$in: int, d: int) returns (g: int)
  free requires d >= 0;
  requires d <= limit;
  ensures g >= g$in;
{
  g := g$in;
  g := g + d;
}

procedure Main(g$in: int, n: int) returns (g: int)
  requires n > 0;
{
  var i: int;
  var $dec1: int;
  g := g$in;
  i := 0;
  while (i < n)
    invariant i <= n;
  {
    $dec1 := n - i;
    assert $dec1 >= 0;
    if (i > 5) {
      goto outer$exit1;
    }
    assume 1 >= 0;
    call g := Inc(g, 1);
    i := i + 1;
    assert (n - i) < $dec1;
  }
outer$exit1:
  assert {:label "g_grew"} g >= (g$in + 1);
}
