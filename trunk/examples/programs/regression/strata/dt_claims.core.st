//#Safe
program Core;

// Claims about terms that the facts must cover: quantified claims over all values, distinct
// constructor terms with free arguments, a selector of a selector, values in a map, through an
// uninterpreted function, through a function with a body, and through a quantified assumption.
// strata verify: all 10 goals pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

function f(l : List) : List;
function hd0(l : List) : int { if List..isCons(l) then List..head(l) else 0 }
function p(l : List) : bool;

procedure Quantified() {
  assert [exhaustive]: forall l : List :: List..isNil(l) || List..isCons(l);
  assert [eta]: forall l : List :: List..isCons(l) ==> l == Cons(List..head!(l), List..tail!(l));
};

procedure Distinct(x : int, y : int, l : List, m : List) {
  assert [cons_nil]: Cons(x, l) != Nil();
  assert [heads]: x != y ==> Cons(x, l) != Cons(y, m);
};

procedure TailTail(l : List) {
  assume [two]: List..isCons(l) && List..isCons(List..tail!(l));
  assert [tt]: l == Cons(List..head!(l), Cons(List..head!(List..tail!(l)), List..tail!(List..tail!(l))));
};

procedure Through(m : Map int List, l : List) {
  assume [m0]: List..isCons(m[0]);
  assert [map]: m[0] == Cons(List..head!(m[0]), List..tail!(m[0]));
  assert [func]: List..isNil(f(l)) || f(l) == Cons(List..head!(f(l)), List..tail!(f(l)));
  assert [body]: hd0(Cons(5, l)) == 5 && hd0(Nil()) == 0;
};

procedure Assumed() {
  assume [all]: forall l : List :: p(l);
  assert [inst]: p(Cons(1, Nil()));
};
