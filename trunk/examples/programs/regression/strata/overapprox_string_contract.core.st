//#Unknown
program Core;

// A string operation in a contract: the check of the precondition at the call is flagged (a
// marker before the call), and so is the body of Q, which assumes it.
//#Result: overapproximation of string operation Str.Length
// strata verify: [nonempty] at the call and [s_self] pass. Ultimate cannot decide it.
procedure Q(s : string)
spec {
  requires [nonempty]: int.gt(str.len(s), 0);
} {
  assert [s_self]: s == s;
};
procedure P() {
  call Q("ab");
};
