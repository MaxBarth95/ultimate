program Core;
function twice(f : int -> int) : int -> int { fun x : int => f(f(x)) }
procedure P() {
  var h : (int -> int) -> int := fun f : int -> int => f(0);
  assert [a]: h(fun x : int => int.add(x, 1)) == 1;
  var t : int -> int := twice(fun x : int => int.add(x, 2));
  assert [b]: t(1) == 5;
  assert [c]: t(1) == 6;
};
