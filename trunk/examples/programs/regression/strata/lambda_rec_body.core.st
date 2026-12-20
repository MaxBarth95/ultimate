//#Safe
program Core;

// A lambda in the body of a `rec` function: the plugin drops the `rec` definition, and with it
// the only use of the lambda; its definition is dropped as unused.
// strata verify: [bad_terminates_0], [bad_terminates_1], [ok] pass. Same verdict.
rec function bad (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else (fun x : int => x)(bad(int.sub(n, 1))) };
procedure P() {
  assert [ok]: true;
};
