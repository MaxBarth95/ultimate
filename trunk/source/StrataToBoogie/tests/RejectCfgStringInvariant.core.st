program Core;

// The same annotation on a reachable block is an error, as in Strata (CFGLoopElimTest.lean,
// program 14): exit 1 with Strata's message.
procedure P(out y : int)
cfg entry {
  entry: { y := 0; goto loop; }
  @[loopInvariant = "y >= 0"]
  loop: { goto loop; }
};
