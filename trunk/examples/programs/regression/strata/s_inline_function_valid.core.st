//#Safe
program Core;

// Control for s_inline_function: every call of pdiv meets its precondition.
// strata verify: [sq_nonneg], [init_calls_pdiv_0], [init_calls_pdiv_0_1], [half] pass. Same
// verdict.
function sq(x : int) : int { int.mul(x, x) }
function pdiv(x : int, y : int) : int requires int.gt(y, 0); { int.div(x, y) }
procedure P(a : int) {
  assert [sq_nonneg]: int.ge(sq(a), 0);
  var r : int := pdiv(a, 2);
  var s : int := if int.gt(a, 0) then pdiv(a, a) else 0;
  assert [half]: int.ge(a, 0) ==> int.le(r, a);
};
