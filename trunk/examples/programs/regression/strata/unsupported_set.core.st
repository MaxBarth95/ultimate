//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: operation `Set.contains` (sets are not supported)
//#NotInResult: polymorphic function
program Core;

// Sets are written with markers (step 12); the plugin rejects them.
procedure P(s : Set int) {
  assert [mem]: Set.contains(Set.insert(s, 1), 1);
};
