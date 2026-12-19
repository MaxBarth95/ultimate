program Core;

// `rec` functions over a datatype, applied to ground constructor terms: the values are
// datatype terms, whose facts come with them in the axioms.
datatype List { Nil(), Cons(head : int, tail : List) };
rec function app (@[cases] xs : List, ys : List) : List
{ if List..isNil(xs) then ys else Cons(List..head!(xs), app(List..tail!(xs), ys)) };
rec function rev (@[cases] xs : List) : List
{ if List..isNil(xs) then Nil() else app(rev(List..tail!(xs)), Cons(List..head!(xs), Nil())) };
rec function len (@[cases] xs : List) : int
{ if List..isNil(xs) then 0 else int.add(1, len(List..tail!(xs))) };
procedure P() {
  assert [rev3]: rev(Cons(1, Cons(2, Cons(3, Nil())))) == Cons(3, Cons(2, Cons(1, Nil())));
  assert [len_app]: len(app(Cons(1, Nil()), Cons(2, Cons(3, Nil())))) == 3;
  assert [head_rev]: List..head!(rev(Cons(1, Cons(2, Nil())))) == 2;
};
