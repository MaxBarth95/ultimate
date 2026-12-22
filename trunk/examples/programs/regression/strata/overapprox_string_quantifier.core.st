//#Unknown
program Core;

// Wrong twin of overapprox_string_quantifier_safe: the claim fails, but with a quantifier over
// strings in the program every counterexample is reported as unknown.
//#Result: overapproximation of a quantifier over strings
// strata verify: [wrong] fails. Ultimate reports unknown instead.
function f(s : string) : int;
axiom [nonneg]: forall s : string :: int.ge(f(s), 0);
procedure P(x : int) {
  assert [wrong]: x == 1;
};
