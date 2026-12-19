program Core;

// Sequences are written with markers (step 12); the plugin rejects them.
procedure P() {
  var s : Sequence int := Sequence.empty<int>();
  assert [len]: Sequence.length(s) == 0;
};
