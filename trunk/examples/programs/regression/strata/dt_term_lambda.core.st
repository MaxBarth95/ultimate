//#Safe
program Core;

// The exporter writes no datatype facts for the terms of a lambda's body. Here the plugin
// evaluates the selector of the constructor term in the body, so the body has no datatype term
// left; the step-15 plugin reported a false UNSAFE (plans/strata-datatype-terms.md).
// strata verify: [ok] passes. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure L() {
  assert [ok]: (fun z : int => Point..x(MkPoint(z, 0)))(3) == 3;
};
