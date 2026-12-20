program Core;
procedure Q(f : int -> int, out r : int)
spec { requires [pos]: forall x : int :: int.gt(f(x), x); ensures [r]: int.gt(r, 0); }
{ r := f(0); };
procedure P(inout g : int -> int) {
  var r : int;
  call Q(fun x : int => int.add(x, 1), out r);
  assert [a]: int.gt(r, 0);
  g := fun x : int => int.mul(x, 2);
  assert [b]: g(3) == 6;
};
