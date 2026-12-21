//#Safe
program Core;

// A constant map in a 0-ary function, the form of Strata-Solidity's type ancestry tables
// (`ancestorsPerType`). The exporter writes the function as a constant with an axiom over
// {:const_array} functions; Ultimate's ICFG builder used to stop on the axiom with
// "No corresponding IProgramFunction for ($mapConst1 ...)".
// strata verify: [zero], [own], [nested_set], [nested_unset] pass. Same verdict.
function zeros () : Map int int {
  mapConst<int>(0)
}
function grid () : Map int (Map int bool) {
  (mapConst<int>(mapConst<int>(false)))[3:=(mapConst<int>(true))]
}
procedure P(i : int, j : int) {
  assert [zero]: zeros[i] == 0;
  var m : Map int int := zeros;
  m[j] := 5;
  assert [own]: i != j ==> m[i] == 0;
  assert [nested_set]: grid[3][j];
  assert [nested_unset]: i != 3 ==> !(grid[i][j]);
};
