//#Safe
program Core;

// Twin of study s36a: sibling blocks declare the same local with different types. The exporter
// names them x and x$v2.
// strata verify: [int_x] and [bool_x] pass. Same verdict.
procedure P(c : bool) {
  if (c) { var x : int := 1; assert [int_x]: x == 1; }
  else { var x : bool := true; assert [bool_x]: x; }
};
