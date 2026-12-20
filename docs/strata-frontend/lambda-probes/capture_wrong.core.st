program Core;
procedure P(y : int) {
  var g : int -> int := fun z : int => int.add(z, y);
  assert [wrong]: g(1) == int.add(2, y);
};
