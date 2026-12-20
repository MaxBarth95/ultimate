program Core;
// A curried lambda: the inner lambda captures the outer argument.
procedure P() {
  var add : int -> (int -> int) := fun x : int => fun y : int => int.add(x, y);
  var add1 : int -> int := add(1);
  assert [ok]: add1(2) == 3;
};
