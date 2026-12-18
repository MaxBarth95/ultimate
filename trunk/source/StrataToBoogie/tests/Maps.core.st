program Core;

// Maps: types, select, update (also nested assignment), mapConst as a {:const_array} function.
type K;
procedure P(m : Map int bool, n : Map K (Map int int), k : K, out o : Map int bool) {
  o := m[1 := true];
  o[2] := false;
  var c : Map int bool := mapConst<int>(true);
  var d : Map K (Map int int) := mapConst<K>(mapConst<int>(0));
  d[k][3] := n[k][4];
  assert [sel]: c[5] && o[1] && d[k][3] == n[k][4];
};
