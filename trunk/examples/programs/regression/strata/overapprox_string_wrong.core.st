//#Unknown
program Core;

// Wrong twin of overapprox_string_unknown: the claim fails in Strata. Its counterexample passes an
// over-approximated operation, so Ultimate reports it as unknown, never as a violation.
//#Result: overapproximation of string operation Str.Length
// strata verify: [len] fails. Ultimate reports unknown instead.
procedure P() {
  assert [len]: str.len(str.concat("ab", "c")) == 4;
};
