//#Unsafe
program Core;

// Twin of study s39b over int: a rec function with `requires false`. Its body is guarded by the
// precondition (Strata's precondElim), so the axiom states nothing contradictory and P keeps
// its counterexample (study S5).
// strata verify: [g_terminates_0], [g_terminates_1], [g_body_calls_g_0] pass,
// [x_zero_after_guarded] fail. Same verdict.
rec function g (n : int) : int
  requires false;
  decreases n
{ int.add(g(n), 1) };
procedure P(x : int) { assert [x_zero_after_guarded]: x == 0; };
