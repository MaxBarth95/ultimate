//#Safe
program Core;

// A function-typed constant fixed by an axiom to a lambda: the lambda is reached through the
// constant, so its definition stays (with Strata's trigger) and the proof uses it.
// strata verify: [ok] pass. Same verdict.
const inc : int -> int;
axiom [def]: inc == (fun x : int => int.add(x, 1));
procedure P() {
  assert [ok]: inc(1) == 2;
};
