//#Unsafe
program Core;

// Twin of study s31b, second half: also when declared in a branch.
// strata verify: [fresh_in_branch] fail. Same verdict.
procedure P(c : bool) {
  if (c) { var y : int; assert [fresh_in_branch]: y == 0; }
};
