program Core;

// Strings are written with markers (step 12); the plugin rejects them.
procedure P(s : string) {
  assert [len]: int.ge(str.len(s), 0);
};
