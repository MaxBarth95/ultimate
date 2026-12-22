//#Safe
program Core;

// More quantifiers over `int` with datatype terms of the bound variable, each a false UNSAFE with
// the step-15 plugin, now exact (plans/strata-datatype-terms.md): a tester, nested constructors and
// selectors of a recursive datatype (with the size facts), an `if` on a tester, a negated `forall`,
// a selector equation that no `v` satisfies, an uninterpreted function of constructor terms, a
// `requires` that the body assumes, an `ensures` that the body proves, a function whose body
// applies a selector to a constructor term, and a function whose body is the `exists`.
// strata verify: all goals pass. Same verdict.
datatype Point { MkPoint(x : int, y : int) };
datatype List { Nil(), Cons(head : int, tail : List) };

function g(p : Point) : int;
function k(v : int) : int { Point..x(MkPoint(v, 0)) }
function fq(a : int) : bool { exists v : int :: Point..x(MkPoint(v, 0)) == a }

procedure Tester(a : int) {
  assert [tester]: exists v : int :: Point..isMkPoint(MkPoint(v, 0)) && v == a;
};
procedure Nested(a : int) {
  assert [nested]: exists v : int :: List..head(List..tail(Cons(0, Cons(v, Nil())))) == a;
};
procedure Ite(a : int) {
  assert [ite]: exists v : int :: (if Point..isMkPoint(MkPoint(v, 0)) then v else 0) == a;
};
procedure NotForall(a : int) {
  assert [notforall]: !(forall v : int :: !(Point..x(MkPoint(v, 0)) == a));
};
procedure SelFalse() {
  assume forall v : int :: !(Point..x(MkPoint(v, 0)) == v);
  assert [selfalse]: false;
};
procedure UfArg() {
  assume forall v : int :: !(g(MkPoint(v, 0)) == g(MkPoint(Point..x(MkPoint(v, 0)), 0)));
  assert [ufarg]: false;
};
procedure Pre(a : int) spec { requires [pre]: forall v : int :: !(Point..x(MkPoint(v, 0)) == a); } {
  assert [assumed_pre]: false;
};
procedure Post(a : int) spec { ensures [post]: exists v : int :: Point..x(MkPoint(v, 0)) == a; } { };
procedure Body(a : int) {
  assert [body]: exists v : int :: k(v) == a;
};
procedure BodyExists(a : int) {
  assert [bodyexists]: fq(a);
};
