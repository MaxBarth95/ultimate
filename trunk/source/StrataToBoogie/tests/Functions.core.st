program Core;

// Functions with a body, `requires` and safe operators (Strata's precondElim writes their
// checks as asserts and lemmas), polymorphic functions (Strata's monomorphizeFunctions), type
// synonyms (expanded) and constants with a value.
type MyInt := int;
type Pair := Map bool MyInt;
const two : MyInt := 2;
function f(x : int) : int { int.add(x, 1) }
function pdiv(x : int, y : int) : int requires int.gt(y, 0); { int.div(x, y) }
function half(x : int) : int { pdiv(x, two) }
function wf(x : int, y : int) : int requires y != 0; { int.safeDiv(x, y) }
function id<T>(x : T) : T { x }
function first<T>(p : Map bool T) : T { p[true] }

procedure P(x : MyInt, p : Pair, out y : int)
spec {
  requires [x_pos]: int.gt(x, 0);
  ensures [y_def]: y == f(x);
}
{
  y := f(x);
  var h : int := half(pdiv(x, x));
  var b : bool := id(int.ge(id(h), 0));
  var c : int := first(p);
  if (x == 0 || int.safeMod(y, x) == 0) { y := int.safeDiv(y, int.sub(x, x)); y := f(x); }
};
