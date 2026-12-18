program Core;

// inout, out and old in every position, and calls whose arguments mix in, inout and out.

// Parameters in mixed order: inputs are x, b, d; outputs are a, b, c, d.
procedure Mix(out a : int, x : int, inout b : int, out c : int, inout d : int)
spec {
  requires [x_pos]: int.gt(x, 0);
  requires [b_pos]: int.ge(b, 0);
  ensures [a_is_x]: a == x;
  ensures [b_up]: b == int.add(old b, x);
  free ensures [c_is_old_d]: c == old d;
  ensures [d_down]: d == int.sub(old d, 1);
}
{
  var i : int := 0;
  a := x;
  c := d;
  assert [b_entry]: b == old b;
  while (int.lt(i, 1))
    invariant [i_le]: int.le(i, 1)
    invariant [b_inv]: b == old b
  {
    i := int.add(i, 1);
  }
  b := int.add(old b, x);
  d := int.sub(old d, 1);
};

// A bodyless callee with inout: old in its ensures refers to the input copy.
procedure Bump(inout z : int, out w : int)
spec {
  ensures [z_up]: z == int.add(old z, 1);
  ensures [w_old]: w == old z;
};

procedure Caller(n : int, inout g : int)
spec {
  requires [g_nonneg]: int.ge(g, 0);
  ensures [g_after]: g == int.add(int.add(old g, n), 1);
}
{
  var a : int;
  var c : int;
  var d : int := 10;
  var w : int;
  assume [n_pos]: int.gt(n, 0);
  call Mix(out a, n, inout g, out c, inout d);
  assert [a_n]: a == n;
  assert [c_10]: c == 10;
  assert [d_9]: d == 9;
  // old g as an argument.
  call Bump(inout g, out w);
  assert [w_g]: w == int.add(old g, n);
};
