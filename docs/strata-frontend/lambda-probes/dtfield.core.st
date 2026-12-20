program Core;
datatype Box { MkBox(fn : int -> int) };
procedure P() {
  var b : Box := MkBox(fun x : int => int.add(x, 1));
  var f : int -> int := Box..fn(b);
  assert [a]: f(1) == 2;
};
