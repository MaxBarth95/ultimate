program Core;

// Duplicate block labels in a CFG body (study s32c): Strata's type error, exit code 1.
procedure P()
cfg entry {
  entry: { goto done; }
  done: { return; }
  done: { return; }
};
