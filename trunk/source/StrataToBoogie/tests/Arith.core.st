program Core;

// int and real operators, truncating division and real literals.
procedure P(a : int, b : int, r : real, s : real) {
  var q : int := int.divT(a, b);
  var m : int := int.modT(a, int.neg(b));
  var e : int := int.add(int.div(a, 3), int.mod(a, 3));
  var t : int := int.safeDivT(a, 2);
  var u : int := int.safeModT(a, 2);
  var x : real := real.add(real.mul(r, 2.5), real.sub(s, 0.125));
  var y : real := real.div(x, real.neg(frac{1, 3}));
  var z : real := frac{7, 1};
  assert [cmp]: real.le(x, x) && real.lt(x, real.add(x, 1.0)) && real.ge(z, 7.0) && real.gt(z, 0.0);
  assert [icmp]: int.le(a, a) && int.ge(a, a) && !int.lt(a, a) && !int.gt(a, a);
};
