//#Unsafe
program Core;

// Control for s37b_map_const: after an update at j, the map is 7 elsewhere, not everywhere.
// strata verify: [wrong] unknown, also with --use-array-theory. Same verdict (not proved).
procedure P(i : int, j : int) {
  var m : Map int int := mapConst<int>(7);
  m[j] := 3;
  assert [wrong]: m[i] == 7;
};
