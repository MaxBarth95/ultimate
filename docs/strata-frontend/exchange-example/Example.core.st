program Core;

const limit : int := 3;

procedure Inc(inout g : int, d : int)
spec {
  free requires [d_nonneg]: int.ge(d, 0);
  requires [d_small]: int.le(d, limit);
  ensures [grows]: int.ge(g, old g);
}
{
  g := int.add(g, d);
};

procedure Main(inout g : int, n : int)
spec { requires [n_pos]: int.gt(n, 0); }
{
  var i : int := 0;
  outer: {
    while (int.lt(i, n))
      decreases int.sub(n, i)
      invariant [i_le]: int.le(i, n)
    {
      if (int.gt(i, 5)) { exit outer; }
      call Inc(inout g, 1);
      i := int.add(i, 1);
    }
  }
  assert [g_grew]: int.ge(g, int.add(old g, 1));
};
