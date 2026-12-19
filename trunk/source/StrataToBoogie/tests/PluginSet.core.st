program Core;

// Sets are written with markers (step 12); the plugin rejects them.
procedure P(s : Set int) {
  assert [mem]: Set.contains(Set.insert(s, 1), 1);
};
