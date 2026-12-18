//#Unsafe
program Core;

// Study S4: the precondition of a selector is a check. `List..head` of `Nil` fails.
//#Result: check init_calls_List..head_0 (precondition of List..head) can be violated
// strata verify: [init_calls_List..head_0] fail; 1 pass. Same verdict.
datatype List { Nil(), Cons(head : int, tail : List) };

procedure P(b : bool) {
  var l : List := Cons(1, Nil());
  if (b) { l := List..tail(l); }
  var h : int := List..head(l);
};
