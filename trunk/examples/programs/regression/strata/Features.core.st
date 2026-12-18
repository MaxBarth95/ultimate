//#Safe
program Core;

// Exercises the step-1 subset beyond the four Strata examples. All checks hold.

procedure Inc(x : int, inout c : int, out d : int)
spec {
  free requires [c_nonneg]: int.ge(c, 0);
  requires int.ge(x, 0);
  ensures [c_up]: (c == int.add(old c, x));
  ensures int.ge(d, 0);
}
{
  c := int.add(c, x);
  d := c;
};

procedure Abs(x : int, out r : int)
spec {
  ensures int.ge(r, 0);
  ensures (r == x || r == int.neg(x));
}
{
  r := if int.lt(x, 0) then int.neg(x) else x;
};

procedure Main(n : int, out s : int)
spec {
  requires int.ge(n, 0);
  ensures int.ge(s, 0);
}
{
  var c : int := 0;
  var d : int;
  var k : int;
  s := 0;
  k := 0;
  call Inc(n, inout c, out d);
  assert [c_is_n]: (c == n);
  outer: {
    while (int.lt(k, n))
      decreases int.sub(n, k)
      invariant int.ge(s, 0)
      invariant int.le(k, n)
    {
      var t : int;
      if * {
        var u : bool := true;
        assume u;
      } else {
        var u : int := int.mod(k, 3);
        t := u;
        s := int.add(s, t);
      }
      if (int.gt(s, 1000)) {
        exit outer;
      }
      k := int.add(k, 1);
    }
  }
  assert [q]: (forall i : int :: int.ge(i, 0) ==> int.ge(int.mul(i, i), 0));
  assert [neg]: (int.div(int.neg(7), 2) == int.neg(4)) <==> (int.mod(int.neg(7), 2) == 1);
  assert (s != int.neg(1));
};
