program Core;
function apply (f : int -> int, x : int) : int { f(x) }
procedure P() {
  var r : int := apply(fun x : int => int.add(x, 1), 5);
  assert [wrong]: r == 7;
};
