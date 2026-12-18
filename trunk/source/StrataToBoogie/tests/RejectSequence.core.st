program Core;

// Sequences are rejected (exit 4).
procedure P() {
  var s : Sequence int := Sequence.empty<int>();
  assert [len]: Sequence.length(s) == 0;
};
