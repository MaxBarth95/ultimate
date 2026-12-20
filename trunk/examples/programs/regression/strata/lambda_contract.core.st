//#Safe
program Core;

// Lambdas in a precondition, a postcondition and a loop invariant, each applied directly.
// strata verify: [post], [inv] pass. Same verdict.
procedure Inc(x : int, out r : int)
spec {
  requires [pre]: (fun z : int => int.ge(z, 0))(x);
  ensures [post]: (fun z : int => int.gt(z, x))(r);
} {
  r := int.add(x, 1);
};
procedure Loop(n : int) {
  var i : int := 0;
  while (int.lt(i, n))
    invariant [inv]: (fun z : int => int.ge(z, 0))(i)
  {
    i := int.add(i, 1);
  }
};
