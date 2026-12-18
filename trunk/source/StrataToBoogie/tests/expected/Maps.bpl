function {:const_array} $mapConst1($x: bool): [int]bool;
function {:const_array} $mapConst2($x: int): [int]int;
function {:const_array} $mapConst3($x: [int]int): [K][int]int;

type K;

procedure P(m: [int]bool, n: [K][int]int, k: K) returns (o: [int]bool)
{
  var c: [int]bool;
  var d: [K][int]int;
  o := m[1 := true];
  o := o[2 := false];
  c := $mapConst1(true);
  d := $mapConst3($mapConst2(0));
  d := d[k := d[k][3 := n[k][4]]];
  assert {:label "sel"} (c[5] && o[1]) && (d[k][3] == n[k][4]);
}
