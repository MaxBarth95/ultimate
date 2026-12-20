program Core;
// A closed lambda passed to a function that applies it: inlining and beta-reduction remove it.
function apply (f : int -> int, x : int) : int { f(x) }
procedure P() {
  var r : int := apply(fun x : int => int.add(x, 1), 5);
  assert [ok]: r == 6;
};
