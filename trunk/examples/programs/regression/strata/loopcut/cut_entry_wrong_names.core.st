//#Unsafe
//#Result: loop invariant x_small can be violated on entry to the loop
//#Result: assert x <= g;
//#NotInResult: $v2
//#NotInResult: $in
program Core;

// The invariant fails on entry to the loop, and the counterexample ends in the assertion that the loop cut
// generates for it, an assertion without attributes. The trace is in Strata names: the local x is x$v2 in Boogie
// (it would clash with the constant x) and the entry value of g is g$in. (The Strata backtranslator threw a
// NullPointerException on an assertion without attributes and kept the Boogie names.)
// strata verify: [x_small] fails (entry).
const x : int;

procedure P(inout g : int, n : int)
spec {
  requires int.lt(g, 1);
}
{
  var x : int := 1;
  while (int.lt(x, n))
    invariant [x_small]: int.le(x, g)
  {
    x := int.add(x, 1);
  }
};
