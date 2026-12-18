//#Unsafe
program Core;

// Twin of study s31b, first half: a fresh var is arbitrary at its declaration.
// strata verify: [fresh_is_zero] fail. Same verdict.
procedure P() {
  var x : int;
  assert [fresh_is_zero]: x == 0;
};
