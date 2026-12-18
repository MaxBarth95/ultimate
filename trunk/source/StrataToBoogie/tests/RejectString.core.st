program Core;

// Strings are rejected (exit 4).
procedure P(s : string) {
  assert [len]: int.ge(str.len(s), 0);
};
