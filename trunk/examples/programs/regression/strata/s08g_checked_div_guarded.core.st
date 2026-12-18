//#Safe
program Core;

// Twin of study s08g, the procedures whose checks hold: int.div has no check, and the check of
// int.safeDiv keeps its short-circuit guard (study U3). Strata's precondElim pass writes the
// check as `assert !(y == 0) ==> !(y == 0)`.
// strata verify: [assert_guarded_calls_Int.SafeDiv_0], [guarded] pass. Same verdict.
procedure Plain(x : int, y : int) { var r : int := int.div(x, y); };
procedure Guarded(x : int, y : int) {
  assert [guarded]: y == 0 || int.safeDiv(x, y) == int.div(x, y);
};
