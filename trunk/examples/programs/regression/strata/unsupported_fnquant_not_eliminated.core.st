//#Unsupported
program Core;

// Quantifiers over a function type that the plugin does not eliminate stay rejected
// (docs/strata-frontend/rec-function-params.md): [inner] applies `f` to a variable bound inside
// its quantifier, [passed] passes `f` to a function, [dt] has a datatype result (its new variable
// would need datatype facts).
//#Result: unsupported: `forall` over `(int -> int)`, a type that contains a function type
//#Result: unsupported: `forall` over `(int -> Point)`, a type that contains a function type
// strata verify: [inner], [passed], [dt] pass.
datatype Point { MkPoint(x : int, y : int) };
function app (g : int -> int, v : int) : int { g(v) }
procedure P() {
  assert [inner]: forall f : int -> int :: forall z : int :: f(z) == f(z);
  assert [passed]: forall f : int -> int :: app(f, 0) == f(0);
  assert [dt]: forall f : int -> Point :: Point..x(f(0)) == Point..x(f(0));
};
