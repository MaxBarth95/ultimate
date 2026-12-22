//#Unsafe
program Core;

// Unsafe twin of sol_mapconst_axiom: the constant map is false everywhere except at row 3.
// strata verify: [wrong] unknown (not proved), like s37b_map_const_wrong. Same verdict (not proved).
function grid () : Map int (Map int bool) {
  (mapConst<int>(mapConst<int>(false)))[3:=(mapConst<int>(true))]
}
procedure P(i : int, j : int) {
  assert [wrong]: grid[i][j];
};
