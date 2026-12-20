//#Unsafe
program Core;

// A havocked function-typed variable is an arbitrary function (a map), known only at the
// points the program assumes.
//#Result: assertion b can be violated
//#NotInResult: assertion a can be violated
// strata verify: [a] pass, [b] fail. Same verdict.
procedure P() {
  var g : int -> int;
  havoc g;
  assume [h]: g(1) == 7;
  assert [a]: g(1) == 7;
  assert [b]: g(2) == 7;
};
