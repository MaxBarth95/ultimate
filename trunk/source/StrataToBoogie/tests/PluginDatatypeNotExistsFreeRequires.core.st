program Core;

// A negated `exists` over a datatype in a free `requires` has universal force in an
// assumption: rejected.
datatype List { Nil(), Cons(head : int, tail : List) };
procedure P(x : int)
spec { free requires [none_x]: !(exists k : List :: List..isCons(k) && List..head!(k) == x); }
{
  assert [unreach]: false;
};
