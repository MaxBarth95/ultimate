//#Safe
program Core;

// Maps: select, update, nested maps and mapConst, which the exporter writes as a
// {:const_array} function.
// strata verify: [const_sel], [upd_sel], [upd_other], [nested] pass. Same verdict.
type Grid := Map int (Map int bool);
procedure P(i : int, j : int) {
  var m : Map int int := mapConst<int>(7);
  assert [const_sel]: m[i] == 7;
  m[j] := 3;
  assert [upd_sel]: m[j] == 3;
  assert [upd_other]: i != j ==> m[i] == 7;
  var g : Grid := mapConst<int>(mapConst<int>(false));
  g[1][2] := true;
  assert [nested]: g[1][2] && !(g[2][1]);
};
