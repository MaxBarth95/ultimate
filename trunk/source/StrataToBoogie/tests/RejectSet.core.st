program Core;

// Sets are rejected (exit 4).
procedure P(s : Set int) {
  assert [mem]: Set.contains(Set.insert(s, 1), 1);
};
