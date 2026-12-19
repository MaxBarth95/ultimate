//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: operation `Sequence.length` (sequences are not supported)
//#NotInResult: polymorphic function
program Core;

// Sequences are written with markers (step 12); the plugin rejects them.
procedure P() {
  var s : Sequence int := Sequence.empty<int>();
  assert [len]: Sequence.length(s) == 0;
};
