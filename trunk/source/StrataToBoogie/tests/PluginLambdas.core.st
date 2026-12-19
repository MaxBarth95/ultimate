program Core;

// Function-typed values (step 13): a lambda becomes a marked function `$lambdaK` of the bound and
// program variables it reads, with a marked axiom that defines `$apply` on it; a function used as
// a value is its eta-expansion; a function-typed value is applied with the marked `$apply`. The
// plugin rejects them.
function add1(x : int) : int { int.add(x, 1) }
function applyTwice(f : int -> int, x : int) : int { f(f(x)) }

procedure P(y : int) {
  var g : int -> int := fun z : int => int.add(z, y);
  assert [a]: g(1) == int.add(1, y);
  assert [b]: applyTwice(add1, 3) == 5;
  assert [c]: forall k : int :: (fun z : int => int.mul(z, k))(2) == int.add(k, k);
};
