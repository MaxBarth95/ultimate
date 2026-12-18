//#Unsafe
program Core;

// Twin of study s08g, procedure Unguarded: the check is not guarded.
// strata verify: [assert_unguarded_calls_Int.SafeDiv_0] fail, [unguarded] pass. Same verdict.
procedure Unguarded(x : int, y : int) {
  assert [unguarded]: int.safeDiv(x, y) == int.div(x, y);
};
