//#Unknown
program Core;

// Wrong twin of overapprox_string_quantifier_safe: the claim fails, but with a quantifier over
// strings in the program every counterexample is reported as unknown. The claim mentions `f`, so
// the axiom is reached and not pruned (pruning.md).
//#Result: overapproximation of a quantifier over strings
// strata verify: [wrong] fails. Ultimate reports unknown instead.
function f(s : string) : int;
axiom [nonneg]: forall s : string :: int.ge(f(s), 0);
procedure P(x : int, s : string) {
  assert [wrong]: x == 1 || int.lt(f(s), 0);
};
