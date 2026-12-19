program Core;

// A `@[loopInvariant]` that is a string, not an expression, on a block that the entry does not
// reach (StrataTest/Transform/CFGLoopElimTest.lean, program 15). As Strata's cfgLoopElim does,
// the exporter drops the annotations of unreachable blocks: no execution checks or assumes them.
// strata verify --vcgen symexec: [y0] passes.
procedure P(out y : int)
spec { ensures [y0]: (y == 0); }
cfg entry {
  entry: { y := 0; goto done; }
  @[loopInvariant = "y >= 0"]
  dead: { goto done; }
  done: { return; }
};
