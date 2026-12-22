//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: lambda whose body has the datatype term `Point..isMkPoint($v0)`
program Core;

// The exporter writes no datatype facts for the terms of a lambda's body, here the tester of the
// variable `p` the lambda reads: the step-15 plugin reported a false UNSAFE
// (plans/strata-datatype-terms.md).
// strata verify: [ok] passes.
datatype Point { MkPoint(x : int, y : int) };

procedure LC(p : Point) {
  var f : int -> bool := fun z : int => Point..isMkPoint(p);
  assert [ok]: f(1);
};
