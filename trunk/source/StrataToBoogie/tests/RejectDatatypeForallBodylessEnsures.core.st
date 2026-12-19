program Core;

// A `forall` over a datatype in the `ensures` of a procedure without a body: its callers assume
// it, and nothing checks it, so it is rejected.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
procedure Oracle(out b : bool)
spec { ensures [all_p]: forall k : List :: p(k); };
procedure Caller() {
  var b : bool;
  call Oracle(out b);
  assert [one]: p(Nil());
};
