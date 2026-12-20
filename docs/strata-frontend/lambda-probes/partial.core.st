program Core;
function add(x : int, y : int) : int { int.add(x, y) }
procedure P() {
  var f : int -> int := add(1);
  assert [a]: f(2) == 3;
  var m : Map int (int -> int);
  m := m[0 := f];
  var g : int -> int := m[0];
  assert [b]: g(5) == 6;
};
