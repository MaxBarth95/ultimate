//#Unsafe
program Core;

// Twin of study s_inline_function: a function with a body is a definition; the precondition of
// a function is checked at each use (Strata's precondElim writes the checks as asserts).
// strata verify: [sq_nonneg], [init_calls_pdiv_0] pass, [init_calls_pdiv_0_1] fail. Same verdict.
function sq(x : int) : int { int.mul(x, x) }
function pdiv(x : int, y : int) : int requires int.gt(y, 0); { int.div(x, y) }
procedure P(a : int) {
  assert [sq_nonneg]: int.ge(sq(a), 0);
  var r : int := pdiv(a, 2);
  var s : int := pdiv(a, a);
};
