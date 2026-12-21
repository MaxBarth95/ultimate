//#Unknown
program Core;

// A claim that needs the meaning of the string operations. Ultimate knows them only as
// uninterpreted functions, so it finds a counterexample, but the counterexample passes an
// over-approximated operation and is reported as unknown, not as a violation.
//#Result: overapproximation of string operation Str.Concat
// strata verify: [len] passes. Ultimate cannot decide it.
procedure P() {
  assert [len]: str.len(str.concat("ab", "c")) == 3;
};
